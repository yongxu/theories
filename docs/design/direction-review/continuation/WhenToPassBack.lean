import FirstOldMessage
import AfterDeparture

/-!
Both protocols work after the same history. Composition needs more.
The first old message at f during the new rounds settles the outcome.
-/
set_option autoImplicit false
namespace ContinuationChoice.Encounter.Field.Renew.Together
open Composite Finset
open JointDecision.Attempts.Futures
open Handoff Handoff.Four Handoff.Four.Local
set_option maxRecDepth 4096
variable {s : Net} {r : Round} {R : List Round} {μ : Shared.Field M} {n : Fin 8}

theorem passQuiet (s : Net) (A B : Script M) (off : quiet s A = true) :
    performed s (A ++ B) = A ++ performed (A.foldl act s) B := by
  induction A generalizing s with
  | nil => rfl
  | cons p A ih =>
    simp only [quiet,Bool.and_eq_true,Bool.not_eq_true'] at off
    simp only [List.cons_append,List.foldl_cons,performed,off.1,Bool.false_eq_true,if_false,
      List.nil_append,act,ih _ off.2]

theorem startOfRun (ok : works s (r::R)) :
    let L := r.1.map Change.call
    Live s.scene.stock L ∧ enabled (run s.scene.stock L) a f ∧
    ∃ rest, performed s ((r::R).flatMap script) = L ++ ([(a,f),(a,f)] ++ rest) := by
  rw [works] at ok
  obtain ⟨on,off,pre,off',_⟩ := ok
  let H := r.1.map Change.call
  have initial : performed s H = H := by
    simpa only [List.append_nil,performed] using passQuiet s H [] off
  have reached := sameStock s H
  rw [initial] at reached
  have active : enabled ((H.foldl act s).scene.stock) a f := by
    cases h : r.2 <;> rw [h] at pre <;> exact pre.1
  refine ⟨on,by rw [reached];exact active,?_⟩
  simp only [List.flatMap_cons,script,List.append_assoc]
  rw [passQuiet s _ _ off,passQuiet _ _ _ off']
  cases r.2 <;> simp [copies]

theorem endpoints (ok : works s (r::R)) (p : before false μ) :
    settled (spoke r.1) (recordedAt s μ ((r::R).flatMap script)) := by
  obtain ⟨live,on,rest,physical⟩ := startOfRun ok
  have first := hidden p _ live
  rw [Bool.false_or] at first
  rw [recordedAt,physical,Shared.sequence,Shared.sequence]
  apply through (firstPair first on)
  intro z m
  apply allAllowed (r::R)
  apply cameFrom s
  rw [physical]
  exact List.mem_append_right _ (List.mem_append_right _ m)

theorem lastWord (b : within n s.scene.stock) (p : before false μ) (w : standing n μ)
    (ok : works s (r::R)) :
    (∀ E, later s μ (r::R) E) ↔ spoke r.1 = false := by
  let T := (afterRounds s (r::R)).scene.stock
  let ν := recordedAt s μ ((r::R).flatMap script)
  have here : within n T := inRange b ok
  have kept : standing n ν := stillStanding w _ _
    (fun i m => allAllowed _ i (cameFrom _ _ m))
  have last : settled (spoke r.1) ν := endpoints ok p
  constructor
  · intro all
    by_contra no
    have yes := Bool.eq_true_of_not_eq_false no
    rw [yes] at last
    have unique : ∃! i, Shared.active T ν i := all []
    have first : Shared.active T ν (key n) :=
      ⟨here.1 (mem_insert_self ..),by rw [kept.2];rfl⟩
    have present : f ∈ stock := by decide
    have more : Shared.active T ν f :=
      ⟨here.1 (mem_insert_of_mem present),by rw [last.2.2];rfl⟩
    exact (goodKey n).1 (mem_union_left _ ((unique.unique first more).symm ▸ present))
  intro no
  rw [no] at last
  have ready : waiting n ν := ⟨kept,by rw [last.2.2];rfl⟩
  exact Shared.beyond (available ready here)

theorem beforeFirst (L : List Change) : spoke L = false ↔ Change.second ∉ L := by
  induction L with
  | nil => simp [spoke]
  | cons j L ih => cases j <;> simp [spoke,ih]

def firstNotes := Shared.bare source Shared.prior

set_option maxHeartbeats 1500000 in
theorem firstConditions :
    within 3 initial.scene.stock ∧ before false firstNotes ∧ standing 3 firstNotes := by
  unfold within before standing permits
  decide +kernel

/-- A complete round must have run. Earlier changes of the other goal
do not matter. There is no restriction on any subsequent round. -/
theorem originalOrder (r : Round) (R : List Round) :
    let s := Shared.prior.foldl act origin
    let μ := recordedAt origin (fun _ => Shared.fresh) Shared.prior
    quiet origin Shared.prior = true ∧ works s (r::R) ∧
      ((∀ E, later s μ (r::R) E) ↔ Change.second ∉ r.1) := by
  have off : quiet origin Shared.prior = true := by decide
  have start : performed origin Shared.prior = Shared.prior := by
    simpa only [List.append_nil,performed] using passQuiet origin Shared.prior [] off
  have ok := continueFrom born.2 (r::R)
  obtain ⟨b,p,w⟩ := firstConditions
  dsimp only [recordedAt]
  rw [start,born.1]
  exact ⟨off,ok,(lastWord b p w ok).trans (beforeFirst r.1)⟩

def trip (j : Change) : Round := ([j,j],0)
def steps (j : Change) : Script M := [j.call,j.call,(a,f),(a,f),(c,f),(c,f)]

/-- When the two hidden changes are the same, the final contact
also occurs twice if the second goal was present at the start. -/
theorem actualTrip (rest : Rest s) (here : v ∈ s.scene.stock) (j : Change) :
    let t := (steps j).foldl write s
    (script (trip j)).foldl act s = t ∧
    (∀ L, performed s (script (trip j) ++ L) = steps j ++ performed t L) ∧
    t.scene.stock = s.scene.stock ∧ Rest t := by
  let H := [j,j].map Change.call
  let D := copies 0
  let z := H.foldl act s
  let y := D.foldl act z
  obtain ⟨_,off,ok⟩ := changes rest [j,j]
  have start : z.scene.stock = s.scene.stock := by
    rw [show z = H.foldl write s from withoutReply off]
    exact Composite.undo _ _ _
  obtain ⟨_,still,_,eq,ready⟩ := deliveredAgain ok 0
  have same : y.scene.stock = s.scene.stock := eq.trans start
  have yes : answer y (c,f) = true := (rightTime ready).mpr (same.symm ▸ here)
  have byHand : (steps j).foldl write s = double y c := by
    change (H ++ D ++ [(c,f),(c,f)]).foldl write s = _
    rw [List.foldl_append,List.foldl_append,← withoutReply off,← withoutReply still]
    rfl
  have end' : act y (c,f) = double y c := if_pos yes
  dsimp only
  rw [byHand]
  refine ⟨?_,?_,(oldStock _ _).trans same,?_⟩
  · change (H ++ D ++ [(c,f)]).foldl act s = _
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact end'
  · intro L
    change performed s (H ++ D ++ [(c,f)] ++ L) = _
    simp only [List.append_assoc]
    rw [passQuiet _ _ _ off,passQuiet _ _ _ still]
    change H ++ (D ++ performed y ((c,f)::L)) = _
    rw [performed,yes,if_pos rfl,end']
    rfl
  rw [← end']
  exact (sameMachine ready).2.2.2.2

/-- The two transmissions of a round trip preserve the sender, change
just the receiver's last bit and clear the product's memory. -/
def pairEffect (p : Call M) (q : M → Mark) (i : M) : Mark :=
  if i = p.2 then ⟨(q i).out,!(q p.1).out,(q i).parity⟩
  else if i = p.1*p.2 then ⟨false,false,false⟩ else q i

def applyPair (z : Net) (p : Call M) := write (write z p) p

theorem readPair {p : Call M} (on : enabled s.scene.stock p.1 p.2) :
    read (applyPair s p) = pairEffect p (read s) := by
  obtain ⟨x,y⟩ := p
  change enabled s.scene.stock x y at on
  have again : enabled (write s (x,y)).scene.stock x y := stay on
  have differentSides : x ≠ y := fun eq => on.2.2 (by rw [eq])
  have l := (different on.2.2).1
  funext i
  rw [applyPair]
  by_cases b : i = y
  · subst i
    rw [atRight again,atLeft on,atRight on]
    simp [pairEffect]
  by_cases a' : i = x
  · subst i
    rw [atLeft again,atLeft on]
    simp [pairEffect,differentSides,l]
  by_cases prod : i = x*y
  · subst i
    have erased : read (write (write s (x,y)) (x,y)) (x*y) = ⟨false,false,false⟩ := by
      generalize zdef : write s (x,y) = z at again ⊢
      simp [read,write,touch,again,b,a',empty]
    rw [erased]
    simp [pairEffect,b]
  rw [remote _ i a' b prod,remote _ i a' b prod]
  simp [pairEffect,b,prod]

/-- A common sender or a common product is allowed. Neither receipt
may be overwritten by the other, and neither sender may be erased. -/
def apart (p q : Call M) : Prop :=
  p.2 ≠ q.2 ∧ p.2 ≠ q.1*q.2 ∧ p.1 ≠ q.2 ∧ p.1 ≠ q.1*q.2

theorem interchange {p q : Call M} (pq : apart p q) (qp : apart q p) (m : M → Mark) :
    pairEffect p (pairEffect q m) = pairEffect q (pairEffect p m) := by
  funext i
  by_cases left : i = p.2
  · subst i
    simp [pairEffect,pq.1,pq.2.1,pq.2.2.1,pq.2.2.2]
  by_cases right : i = q.2
  · subst i
    simp [pairEffect,qp.1,qp.2.1,qp.2.2.1,qp.2.2.2]
  simp only [pairEffect,if_neg left,if_neg right]
  split_ifs <;> rfl

def lastPairs (m : M → Mark) := pairEffect (c,f) (pairEffect (a,f) m)

theorem movePast (j : Change) (m : M → Mark) :
    pairEffect j.call (lastPairs m) = lastPairs (pairEffect j.call m) := by
  have h : apart j.call (c,f) ∧ apart (c,f) j.call ∧
      apart j.call (a,f) ∧ apart (a,f) j.call := by
    cases j <;> unfold apart <;> decide
  unfold lastPairs
  rw [interchange h.1 h.2.1,interchange h.2.2.1 h.2.2.2]

theorem readTrip (rest : Rest s) (here : v ∈ s.scene.stock) (j : Change) :
    let t := (script (trip j)).foldl act s
    t.scene.stock = s.scene.stock ∧ Rest t ∧
    read t = lastPairs (pairEffect j.call (read s)) := by
  obtain ⟨eq,_,same,end'⟩ := actualTrip rest here j
  dsimp only
  rw [eq]
  refine ⟨same,end',?_⟩
  let z := applyPair s j.call
  let y := applyPair z (a,f)
  have fst : enabled s.scene.stock j.call.1 j.call.2 := (hiddenChange rest j).1
  have heq : z.scene.stock = s.scene.stock := Composite.undo _ _ _
  have next : enabled z.scene.stock a f := by
    rw [heq]
    exact possible rest.present (by decide)
  have last : enabled y.scene.stock c f := by
    rw [show y.scene.stock = z.scene.stock from Composite.undo _ _ _,heq]
    exact possible rest.present (by decide)
  change read (applyPair y (c,f)) = _
  rw [readPair (p := (c,f)) last,readPair (p := (a,f)) next,readPair fst]
  rfl

/-- The two new memory fields agree everywhere, even without assuming
the original seventeen encounters. The old receiving levels at f differ. -/
theorem crossed (rest : Rest s) (here : v ∈ s.scene.stock)
    (b : within n s.scene.stock) (p : before false μ) (w : standing n μ) :
    let P := [trip .first,trip .second]
    let Q := [trip .second,trip .first]
    let X := afterRounds s P
    let Y := afterRounds s Q
    X.scene.stock = s.scene.stock ∧ Y.scene.stock = s.scene.stock ∧ read X = read Y ∧
    recordedAt s μ (P.flatMap script) f = ⟨true,3⟩ ∧
    recordedAt s μ (Q.flatMap script) f = ⟨true,2⟩ ∧
    ∀ more, (∀ E, later s μ (P ++ more) E) ∧ ¬ (∀ E, later s μ (Q ++ more) E) := by
  have both (i j : Change) :
      let t := afterRounds s [trip i,trip j]
      t.scene.stock = s.scene.stock ∧
        read t = lastPairs (lastPairs (pairEffect j.call (pairEffect i.call (read s)))) := by
    obtain ⟨e,r,m⟩ := readTrip rest here i
    obtain ⟨e',_,m'⟩ := readTrip r (e.symm ▸ here) j
    dsimp only [afterRounds]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.foldl_append]
    refine ⟨e'.trans e,?_⟩
    rw [m',m,movePast]
  obtain ⟨eq,x⟩ := both .first .second
  obtain ⟨eq',y⟩ := both .second .first
  have swap : apart Change.second.call Change.first.call ∧
      apart Change.first.call Change.second.call := by unfold apart; decide
  have all := continueFrom rest
  refine ⟨eq,eq',?_,(endpoints (all [trip .first,trip .second]) p).2.2,
    (endpoints (all [trip .second,trip .first]) p).2.2,?_⟩
  · exact x.trans ((congrArg (fun q => lastPairs (lastPairs q))
      (interchange swap.1 swap.2 (read s))).trans y.symm)
  intro more
  exact ⟨(lastWord b p w (all (trip .first :: trip .second :: more))).mpr rfl,
    fun ok => Bool.noConfusion
      ((lastWord b p w (all (trip .second :: trip .first :: more))).mp ok)⟩

/-- The receiver annotates its request at the same instant as making it.
Only its own existing level and the bit just sent under the old rule are
needed in addition to the usual local decision to request a repeat. -/
def offer (requested sent : Bool) (mine : Shared.Tag) : Bool :=
  requested && sent && (mine.level == 3)

/-- The requested repeat is part of the current action. The observer gets
both memories, the stock and the unused suffix after that action.
There is no suffix input to offer. -/
def remaining (s : Net) (μ : Shared.Field M) :
    Script M → Option (Net × Shared.Field M × Script M)
  | [] => none
  | p::L =>
    if offer (answer s p) (μ p.1).sent (μ p.2) then
      some (act s p,recordedAt s μ [p],L)
    else remaining (act s p) (recordedAt s μ [p]) L

theorem performedAppend (s : Net) (L K : Script M) :
    performed s (L ++ K) = performed s L ++ performed (L.foldl act s) K := by
  induction L generalizing s with
  | nil => rfl
  | cons p L ih =>
    simp only [List.cons_append,performed,List.foldl_cons,List.append_assoc,ih]

private theorem notesAppend (s : Net) (μ : Shared.Field M) (L K : Script M) :
    recordedAt s μ (L ++ K) = recordedAt (L.foldl act s) (recordedAt s μ L) K := by
  unfold recordedAt
  rw [performedAppend,Shared.sequence,sameStock]

private theorem skipQuiet (s : Net) (μ : Shared.Field M) (L K : Script M)
    (off : quiet s L = true) :
    remaining s μ (L ++ K) = remaining (L.foldl act s) (recordedAt s μ L) K := by
  induction L generalizing s μ with
  | nil => rfl
  | cons p L ih =>
    simp only [quiet,Bool.and_eq_true,Bool.not_eq_true'] at off
    have done : recordedAt s μ (p::L) =
        recordedAt (act s p) (recordedAt s μ [p]) L := notesAppend s μ [p] L
    have still : quiet (act s p) L = true := by simpa [act,off.1] using off.2
    rw [List.cons_append,remaining,List.foldl_cons,done]
    simpa only [offer,off.1,Bool.false_and,Bool.false_eq_true,if_false] using
      ih (act s p) (recordedAt s μ [p]) still

private theorem readyBeforeLast (ok : works s (r::R)) (p : before false μ) :
    settled (spoke r.1) (recordedAt s μ (r.1.map Change.call ++ copies r.2)) := by
  obtain ⟨live,on,_⟩ := startOfRun ok
  have first := hidden p _ live
  rw [Bool.false_or] at first
  obtain ⟨_,off,_,pre,_⟩ := ok
  have done : performed s (r.1.map Change.call ++ copies r.2) =
      r.1.map Change.call ++ copies r.2 := by
    rw [passQuiet _ _ _ off]
    simpa only [List.append_nil,performed] using
      congrArg (r.1.map Change.call ++ ·) (passQuiet _ _ [] pre)
  obtain ⟨tail,h⟩ : ∃ tail, copies r.2 = [(a,f),(a,f)] ++ tail := by
    cases r.2 <;> simp [copies]
  rw [recordedAt,done,h,Shared.sequence,Shared.sequence]
  apply through (firstPair first on)
  intro i m
  apply allAllowed [r]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,script,h]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ m))

private theorem atEnd (ok : works s (r::R)) (μ : Shared.Field M) :
    let t := (r.1.map Change.call).foldl act s
    let z := (copies r.2).foldl act t
    let ν := recordedAt s μ (r.1.map Change.call ++ copies r.2)
    remaining s μ ((r::R).flatMap script) =
      if offer (answer z (c,f)) (ν c).sent (ν f) then
        some ((script r).foldl act s,recordedAt s μ (script r),R.flatMap script)
      else remaining ((script r).foldl act s) (recordedAt s μ (script r)) (R.flatMap script) := by
  obtain ⟨_,off,_,pre,_⟩ := ok
  simp only [List.flatMap_cons,script,List.append_assoc,List.cons_append,List.nil_append,
    List.foldl_append,List.foldl_cons,List.foldl_nil]
  rw [skipQuiet _ _ _ _ off,skipQuiet _ _ _ _ pre,remaining]
  simp only [notesAppend]

private theorem refuse (bad : settled true μ) (bit : Bool) :
    offer bit (μ c).sent (μ f) = false := by
  rw [bad.2.1,bad.2.2]
  cases bit <;> rfl

private theorem moreRounds (ok : works s (r::R)) : works ((script r).foldl act s) R := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rest⟩ := ok
  exact rest

private theorem noOffer (ok : works s R) (bad : settled true μ) :
    remaining s μ (R.flatMap script) = none := by
  induction R generalizing s μ with
  | nil => rfl
  | cons r R ih =>
    have tag : settled true (recordedAt s μ (script r)) := by
      apply through bad
      intro i m
      apply allAllowed [r]
      simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using cameFrom s _ m
    have atCall : settled true (recordedAt s μ (r.1.map Change.call ++ copies r.2)) := by
      apply through bad
      intro i m
      apply allAllowed [r]
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,script]
      exact List.mem_append_left _ (cameFrom s _ m)
    rw [atEnd ok,refuse atCall,if_neg (by decide)]
    exact ih (moreRounds ok) tag

private theorem stillThere (here : v ∈ s.scene.stock) (L : List Change) (no : spoke L = false) :
    v ∈ ((L.map Change.call).foldl act s).scene.stock := by
  have stays (z : Net) (a0 : v ∈ z.scene.stock) : v ∈ (write z (e,d)).scene.stock := by
    change v ∈ step z.scene.stock e d
    rw [step]
    split
    · rwa [other _ (by decide : v ≠ e*d)]
    exact a0
  induction L generalizing s with
  | nil => exact here
  | cons j L ih =>
    cases j with
    | second => cases no
    | first =>
      rw [List.map_cons,List.foldl_cons,Change.call]
      apply ih _ no
      rw [act]
      split
      · exact stays _ (stays _ here)
      exact stays _ here

theorem repeatFromHere {s : Net} {r : Round} (ok : works s [r])
    (here : v ∈ s.scene.stock) (h : spoke r.1 = false) :
    let t := (r.1.map Change.call).foldl act s
    answer ((copies r.2).foldl act t) (c,f) = true := by
  obtain ⟨_,_,_,_,_,back,on,correct,_⟩ := ok
  have yes := (criterion on _).mp correct
  rw [products.2.1,back] at yes
  exact yes.mpr (stillThere here r.1 h)

private theorem finalRepeat (r : Round) (h : spoke r.1 = false) :
    let s := Shared.prior.foldl act origin
    let t := (r.1.map Change.call).foldl act s
    answer ((copies r.2).foldl act t) (c,f) = true := by
  apply repeatFromHere (originalOrder r []).2.1 _ h
  rw [born.1]
  change v ∈ formed.stock
  rw [formation.2.1]
  decide

/-- With the original history there is no external instruction to inspect
a round boundary. The first annotated repeat leaves exactly the first
round's final state, with all later scheduled rounds still unconsumed,
or no offer occurs. This grants no power over other sites. -/
theorem firstOffer (r : Round) (R : List Round) :
    let s := Shared.prior.foldl act origin
    let μ := recordedAt origin (fun _ => Shared.fresh) Shared.prior
    let result := remaining origin (fun _ => Shared.fresh)
      (Shared.prior ++ (r::R).flatMap script)
    (result = some (afterRounds s [r],recordedAt s μ (script r),R.flatMap script) ∧
       ∀ G E, later s μ (r::G) E) ∨
    (result = none ∧ ∀ G, ¬ ∀ E, later s μ (r::G) E) := by
  let s := Shared.prior.foldl act origin
  let μ := recordedAt origin (fun _ => Shared.fresh) Shared.prior
  have all (G : List Round) := originalOrder r G
  have off := (all R).1
  have p : before false μ := by
    have actual : performed origin Shared.prior = Shared.prior := by
      simpa only [List.append_nil,performed] using passQuiet origin Shared.prior [] off
    unfold μ recordedAt
    rw [actual]
    exact firstConditions.2.1
  have ok : works s (r::R) := (all R).2.1
  have tag := readyBeforeLast ok p
  dsimp only
  rw [skipQuiet _ _ _ _ off,atEnd ok]
  cases h : spoke r.1 with
  | false =>
    left
    refine ⟨?_,fun G => (all G).2.2.mpr ((beforeFirst _).mp h)⟩
    have repeatNow := finalRepeat r h
    rw [h] at tag
    let ν := recordedAt s μ (r.1.map Change.call ++ copies r.2)
    have right : offer true (ν c).sent (ν f) = true := by
      unfold ν
      rw [tag.2.1,tag.2.2];rfl
    rw [repeatNow,right,if_pos rfl]
    simp only [afterRounds,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rfl
  | true =>
    right
    refine ⟨?_,fun G laterAll => Bool.noConfusion (h.symm.trans
      ((beforeFirst _).mpr ((all G).2.2.mp laterAll)))⟩
    rw [h] at tag
    rw [refuse tag,if_neg (by decide)]
    have after : settled true (recordedAt s μ (script r)) := by
      simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil,h] using endpoints (all []).2.1 p
    exact noOffer (moreRounds ok) after

/-- Without a new channel to the old speaker, give it even the number
of completed rounds, the entire stock and everybody's new memory.
Together with its own old mark these still cannot settle the question. -/
theorem missingAtSpeaker (rest : Rest s) (here : v ∈ s.scene.stock)
    (b : within n s.scene.stock) (p : before false μ) (w : standing n μ) :
    let report := fun G : List Round =>
      (G.length,(afterRounds s G).scene.stock,read (afterRounds s G),
        recordedAt s μ (G.flatMap script) (key n))
    ¬ ∃ judge : (Nat × State M × (M → Mark) × Shared.Tag) → Prop,
      ∀ G, (∀ E, later s μ G E) ↔ judge (report G) := by
  intro report judge
  have mustAgree := (Dao.Core.Observation.readsOffIffFibers report
    (fun G => ∀ E, later s μ G E)).mp judge
  have speaker (G : List Round) :
      recordedAt s μ (G.flatMap script) (key n) = ⟨true,2⟩ :=
    (stillStanding w _ _ (fun i m => allAllowed _ i (cameFrom _ _ m))).2
  obtain ⟨x,y,same,_,_,laterBoth⟩ := crossed rest here b p w
  have split := laterBoth []
  simp only [List.append_nil] at split
  apply split.2
  apply (mustAgree [trip .first,trip .second] [trip .second,trip .first] _).mp split.1
  unfold report
  rw [x,y,same,speaker,speaker]
  rfl

/-! The two existing delivery orders. A designated voter must have
received the mark before using a slot. Other votes can arrive earlier.
Silence does not advance a later slot. -/
namespace Receipt
open RosterRevoke JointDecision
open JointDecision.AfterDeparture (schedule expired)

inductive Voter where
  | one
  | three

def Voter.id : Voter → Nat
  | .one => 1
  | .three => 3

/-- Last usable position in the less favorable of the two orders. -/
def Voter.lastSlot : Voter → Nat
  | .one => 2
  | .three => 1

def withhold (i : Voter) : Nat → List Notice → List Notice
  | 0,w => w
  | _+1,[] => []
  | n+1,.arrived j::rest =>
      if j = i.id then withhold i n rest else .arrived j :: withhold i n rest
  | n+1,.tick::rest => .tick :: withhold i n rest
  | n+1,.restart::rest => .restart :: withhold i n rest

/-- k full beats have elapsed when polling opens. Take the timed prefix
before suppressing early arrivals. Only the indicated voter waits. -/
def timely (w : Bool → List Notice) (i : Voter) (C : Team Nat) (k due wait : Nat) :=
  ∀ b, ∃ j, j + k ≤ due ∧ Window.lifted late 2 (withhold i wait ((w b).take j)) C

private def fullPoll (w : List Notice) :=
  Window.catchFirst late 2 [] (Window.untilClose w)

private theorem needed (w : List Notice) (C : Team Nat) :
    Window.lifted late 2 w C ↔ fullPoll w = true ∧ C 1 ∧ C 3 := by
  have h := JointPoll.both w w.length C
  rw [AfterDeparture.totals] at h
  simpa only [OneWindow.poll,List.take_length,fullPoll] using h

private def lastIn (i : Voter) (b : Bool) : Nat :=
  match i with
  | .one => 2
  | .three => if b then 1 else 3

set_option maxHeartbeats 1200000 in
private theorem slots (i : Voter) (b : Bool) (j wait : Nat) :
    fullPoll (withhold i wait ((schedule b).take j)) = true ↔
      fullPoll ((schedule b).take j) = true ∧ wait < lastIn i b := by
  have split (d : Nat) : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ ∃ n, d = n+4 := by
    by_cases h : d < 4
    · omega
    exact .inr (.inr (.inr (.inr ⟨d-4,by omega⟩)))
  have noneLeft (v : Voter) (n : Nat) : withhold v n [] = [] := by cases n <;> rfl
  have tooLate (n : Nat) : ¬ n + 4 < 3 := by omega
  rcases split j with rfl | rfl | rfl | rfl | ⟨t,rfl⟩ <;>
    rcases split wait with rfl | rfl | rfl | rfl | ⟨u,rfl⟩ <;>
    cases i <;> cases b <;>
    simp [schedule,lastIn,withhold,Voter.id,noneLeft,tooLate] <;> decide

theorem lastDelivery (i : Voter) (C : Team Nat) (k due wait : Nat) :
    timely schedule i C k due wait ↔
      C 1 ∧ C 3 ∧ k + 3 ≤ due ∧ wait < i.lastSlot := by
  have order (b : Bool) (j : Nat) :
      Window.lifted late 2 (withhold i wait ((schedule b).take j)) C ↔
        (OneWindow.poll late 2 (schedule b) j JointPoll.all ∧ wait < lastIn i b) ∧ C 1 ∧ C 3 := by
    rw [needed,slots,AfterDeparture.totals]
    rfl
  rw [← AfterDeparture.deadline]
  constructor
  · intro ok
    obtain ⟨j,_,h⟩ := ok true
    obtain ⟨⟨_,seen⟩,first,third⟩ := (order true j).mp h
    have limit : lastIn i true = i.lastSlot := by cases i <;> rfl
    refine ⟨first,third,?_,limit ▸ seen⟩
    intro b
    obtain ⟨a,early,hit⟩ := ok b
    exact ⟨a,early,((order b a).mp hit).1.1⟩
  rintro ⟨one,three,ok,early⟩ b
  obtain ⟨j,le,hit⟩ := ok b
  have slack : i.lastSlot ≤ lastIn i b := by cases i <;> cases b <;> decide
  exact ⟨j,le,(order b j).mpr ⟨⟨hit,Nat.lt_of_lt_of_le early slack⟩,one,three⟩⟩

/-- A restart after a tick never creates another opportunity in this term. -/
theorem tooLate (i : Voter) (C : Team Nat) (k due wait : Nat) :
    ¬ timely expired i C k due wait := by
  intro ok
  obtain ⟨j,_,hit⟩ := ok false
  have called := ((needed _ C).mp hit).1
  have shut : fullPoll (withhold i wait ((expired false).take j)) = false := by
    cases j with
    | zero => cases wait <;> rfl
    | succ j =>
      cases wait with
      | zero => cases j <;> rfl
      | succ h => cases i <;> cases j <;> cases h <;> rfl
  exact Bool.noConfusion (called.symm.trans shut)

/-- One beat per actual contact, including an immediate repeat. Stop as
soon as a marked repeat has run. A later scheduled contact is never read. -/
def stamp (s : Net) (μ : Shared.Field M) : Script M → Option Nat
  | [] => none
  | p::L =>
    let cost := if answer s p then 2 else 1
    if offer (answer s p) (μ p.1).sent (μ p.2) then some cost
    else (stamp (act s p) (recordedAt s μ [p]) L).map (cost + ·)

/-- The online count agrees with a separate count on the executed prefix. -/
private theorem readClock (s : Net) (μ : Shared.Field M) (L : Script M) :
    match remaining s μ L with
    | none => stamp s μ L = none
    | some result => result.2.2.length < L.length ∧
        stamp s μ L = some (performed s (L.take (L.length - result.2.2.length))).length := by
  induction L generalizing s μ with
  | nil => rfl
  | cons p L ih =>
    have spent (u : Script M) : (performed s (p::u)).length =
        (if answer s p then 2 else 1) + (performed (act s p) u).length := by
      rw [performed]
      cases answer s p <;> simp <;> omega
    rw [remaining,stamp]
    by_cases sent : offer (answer s p) (μ p.1).sent (μ p.2) = true
    · rw [if_pos sent,if_pos sent]
      simp [spent,show ∀ t, performed t [] = [] from fun _ => rfl]
    rw [if_neg sent,if_neg sent]
    specialize ih (act s p) (recordedAt s μ [p])
    cases h : remaining (act s p) (recordedAt s μ [p]) L with
    | none =>
      rw [h] at ih
      change stamp _ _ L = none at ih
      rw [ih];rfl
    | some z =>
      rw [h] at ih
      obtain ⟨less,time⟩ := ih
      have sub : L.length + 1 - z.2.2.length = (L.length - z.2.2.length) + 1 := by omega
      refine ⟨by rw [List.length_cons];omega,?_⟩
      rw [List.length_cons,sub,List.take_succ_cons,spent,time,Option.map_some]

def firstMark (r : Round) (R : List Round) :=
  stamp origin (fun _ => Shared.fresh) (Shared.prior ++ (r::R).flatMap script)

def finish (r : Round) := 21 + r.1.length + 2*r.2

theorem measured (r : Round) (no : Change.second ∉ r.1) :
    (performed origin (Shared.prior ++ script r)).length = finish r := by
  obtain ⟨off,ok,_⟩ := originalOrder r []
  obtain ⟨_,quiet,_,pre,_⟩ := ok
  have again := finalRepeat r ((beforeFirst _).mpr no)
  have size (n : Nat) : (copies n).length = 2 + 2*n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [copies,List.length_cons,ih];omega
  rw [passQuiet _ _ _ off,script,List.append_assoc,passQuiet _ _ _ quiet,passQuiet _ _ _ pre]
  rw [performed,if_pos again]
  simp only [List.length_append,List.length_map,size,performed,List.length_cons,
    List.length_nil,finish,show Shared.prior.length = 17 by decide]
  omega

/-- What has been sent by a given beat? Zero budget does not even
inspect the next contact. An unfinished repeat cannot release a mark. -/
def emitted (s : Net) (μ : Shared.Field M) : Nat → Script M → Bool
  | 0,_ => false
  | _+1,[] => false
  | t+1,p::L =>
    let cost := if answer s p then 2 else 1
    if cost ≤ t+1 then
      offer (answer s p) (μ p.1).sent (μ p.2) ||
        emitted (act s p) (recordedAt s μ [p]) (t+1-cost) L
    else false

private theorem emittedBy (s : Net) (μ : Shared.Field M) (t : Nat) (L : Script M) :
    emitted s μ t L = true ↔ ∃ a, stamp s μ L = some a ∧ a ≤ t := by
  induction L generalizing s μ t with
  | nil => cases t <;> simp [emitted,stamp]
  | cons p L ih =>
    let cost := if answer s p then 2 else 1
    have pos : 0 < cost := by unfold cost;split <;> decide
    change _ ↔ ∃ a, (if offer (answer s p) (μ p.1).sent (μ p.2) then some cost
      else (stamp (act s p) (recordedAt s μ [p]) L).map (cost + ·)) = some a ∧ _
    cases t with
    | zero =>
      rw [emitted]
      split <;> simp only [Option.map_eq_some_iff,Option.some.injEq] <;> grind
    | succ t =>
      rw [emitted]
      change ((if cost ≤ t+1 then _ else _) = true) ↔ _
      by_cases h : offer (answer s p) (μ p.1).sent (μ p.2) = true
      · simp [h]
      rw [if_neg h]
      simp only [Option.map_eq_some_iff]
      split
      · rw [Bool.or_eq_true,ih]
        grind
      grind

def heard (s : Net) (μ : Shared.Field M) (delay t : Nat) (L : Script M) :=
  emitted s μ (t - delay) L

/-- The answer is unchanged by cutting off the unread schedule. A
repeat consumes another beat and leaves even less time for later calls. -/
private theorem cutOff (s : Net) (μ : Shared.Field M) (L : Script M) (n t : Nat) (le : t ≤ n) :
    emitted s μ t (L.take n) = emitted s μ t L := by
  induction L generalizing s μ n t with
  | nil => rw [List.take_nil]
  | cons p L ih =>
    cases t with
    | zero => simp [emitted]
    | succ t =>
      cases n with
      | zero => omega
      | succ n =>
        rw [List.take_succ_cons,emitted,emitted]
        have time : t+1 - (if answer s p then 2 else 1) ≤ n := by split <;> omega
        rw [ih _ _ n _ time]

theorem heardPrefix (s : Net) (μ : Shared.Field M) (delay t : Nat) (L : Script M) :
    heard s μ delay t (L.take (t - delay)) = heard s μ delay t L :=
  cutOff s μ L _ _ le_rfl

private theorem heardBy (s : Net) (μ : Shared.Field M) (delay t : Nat) (L : Script M) :
    heard s μ delay t L = true ↔ ∃ a, stamp s μ L = some a ∧ a + delay ≤ t := by
  rw [heard,emittedBy]
  have start : stamp s μ L ≠ some 0 := by
    cases L with
    | nil => simp [stamp]
    | cons p L =>
      rw [stamp]
      intro e
      cases ha : answer s p <;>
        cases hb : offer (answer s p) (μ p.1).sent (μ p.2) <;>
        simp only [ha] at hb <;> simp [ha,hb,Option.map_eq_some_iff] at e
  cases h : stamp s μ L <;> simp
  grind

/-- A silent opportunity still consumes one beat. Filtering is local
to the current opportunity, even when its sender appears again later. -/
def received (i : Voter) (arrived : Nat → Bool) (k : Nat) : List Notice → List Notice
  | [] => []
  | .arrived j::w =>
    if j = i.id ∧ arrived (k+1) = false then received i arrived (k+1) w
    else .arrived j :: received i arrived (k+1) w
  | .tick::w => .tick :: received i arrived (k+1) w
  | .restart::w => .restart :: received i arrived (k+1) w

private theorem prefixSlots (i : Voter) (arrived : Nat → Bool) (k wait : Nat) (w : List Notice)
    (h : ∀ n, n < w.length → (arrived (k+1+n) = false ↔ n < wait)) :
    received i arrived k w = withhold i wait w := by
  induction w generalizing k wait with
  | nil => cases wait <;> rfl
  | cons x w ih =>
    have now := h 0 (by simp)
    rw [Nat.add_zero] at now
    have tail : received i arrived (k+1) w = withhold i (wait-1) w := by
      apply ih
      intro n bound
      rw [Nat.add_assoc, Nat.add_comm 1, h _ (by simpa using bound)]
      omega
    cases x <;> cases wait <;> simp [received,withhold,now,tail]

private theorem throughSlot (s : Net) (μ : Shared.Field M) (L : Script M) (i : Voter)
    (k delay due j : Nat) (w : List Notice) (h : j+k ≤ due) :
    received i (fun t => heard s μ delay t L) k (w.take j) =
      withhold i (match stamp s μ L with
        | none => due
        | some t => t + delay - (k+1)) (w.take j) := by
  apply prefixSlots
  intro n bound
  rw [List.length_take] at bound
  simp only [← Bool.not_eq_true,heardBy]
  cases stamp s μ L <;> simp <;> omega

/-- For each slot use only the presence of the mark by that beat.
The poll still needs timely consent in both delivery orders. -/
def atPoll (w : Bool → List Notice) (L : Script M) (i : Voter) (C : Team Nat)
    (k delay due : Nat) :=
  let arrived := fun t => heard origin (fun _ => Shared.fresh) delay t L
  ∀ b, ∃ j, j+k ≤ due ∧ Window.lifted late 2 (received i arrived k ((w b).take j)) C

/-- The retrospective wait is a calculation on a timed prefix. It need
not be supplied to any participant, including on silent histories. -/
private theorem reducePoll (w : Bool → List Notice) (L : Script M) (i : Voter) (C : Team Nat)
    (k delay due : Nat) :
    atPoll w L i C k delay due ↔
      timely w i C k due (match stamp origin (fun _ => Shared.fresh) L with
        | none => due
        | some t => t + delay - (k+1)) := by
  unfold atPoll timely
  dsimp only
  apply forall_congr'
  intro b
  apply exists_congr
  intro j
  apply and_congr_right
  intro h
  rw [throughSlot _ _ _ _ _ _ _ _ _ h]

theorem closedPoll (L : Script M) (i : Voter) (C : Team Nat) (k delay due : Nat) :
    ¬ atPoll expired L i C k delay due := by
  rw [reducePoll]
  exact tooLate i C k due _

def byDeadline (r : Round) (R : List Round) (i : Voter) (C : Team Nat)
    (k delay due : Nat) :=
  atPoll schedule (Shared.prior ++ (r::R).flatMap script) i C k delay due

private theorem whenMarked (r : Round) (R : List Round) :
    firstMark r R = if Change.second ∈ r.1 then none else some (finish r) := by
  have time := readClock origin (fun _ => Shared.fresh)
    (Shared.prior ++ (r::R).flatMap script)
  rcases firstOffer r R with ⟨done,yes⟩ | ⟨absent,no⟩
  · have before := (originalOrder r R).2.2.mp (yes R)
    rw [done] at time
    rw [if_neg before,firstMark,time.2]
    simp only [List.flatMap_cons,← List.append_assoc,List.length_append]
    rw [Nat.add_sub_cancel,← List.length_append,List.take_left,measured r before]
  have past : Change.second ∈ r.1 := by
    by_contra before
    exact no R ((originalOrder r R).2.2.mpr before)
  rw [absent] at time
  rw [if_pos past]
  exact time

theorem heardAt (r : Round) (R : List Round) (delay t : Nat) :
    heard origin (fun _ => Shared.fresh) delay t (Shared.prior ++ (r::R).flatMap script) = true ↔
      Change.second ∉ r.1 ∧ finish r + delay ≤ t := by
  rw [heardBy]
  change (∃ a, firstMark r R = some a ∧ _) ↔ _
  rw [whenMarked]
  by_cases h : Change.second ∈ r.1 <;> simp [h]

/-- This is one observed prefix of one order, even when the other
order will fail. No future cutoff or successful vote is assumed. -/
def passed (r : Round) (R : List Round) (i : Voter) (C : Team Nat)
    (k delay : Nat) (b : Bool) (j : Nat) :=
  let L := Shared.prior ++ (r::R).flatMap script
  let arrived := fun t => heard origin (fun _ => Shared.fresh) delay t L
  Window.lifted late 2 (received i arrived k ((schedule b).take j)) C

/-- A vote on one of the two schedules cannot pass before the mark.
In particular, only one order has to be observed for this implication. -/
theorem afterMark {r : Round} {R : List Round} {i : Voter} {C : Team Nat}
    {k delay j : Nat} {b : Bool} (ok : passed r R i C k delay b j) :
    Change.second ∉ r.1 ∧ finish r + delay ≤ k+j := by
  let L := Shared.prior ++ (r::R).flatMap script
  have hit := ((needed _ C).mp ok).1
  by_contra absent
  have quiet : ∀ t, t ≤ k+j → heard origin (fun _ => Shared.fresh) delay t L = false := by
    intro t lim
    rw [← Bool.not_eq_true,heardAt r R]
    exact fun h => absent ⟨h.1,h.2.trans lim⟩
  let arrived := fun t => heard origin (fun _ => Shared.fresh) delay t L
  have silent : received i arrived k ((schedule b).take j) =
      withhold i j ((schedule b).take j) := by
    apply prefixSlots
    intro n small
    rw [List.length_take] at small
    exact iff_of_true (quiet _ (by omega)) (by omega)
  rw [silent] at hit
  have no : fullPoll (withhold i j ((schedule b).take j)) = false := by
    cases j with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => cases i <;> cases b <;> rfl
      | succ j =>
        cases j with
        | zero => cases i <;> cases b <;> rfl
        | succ j => cases i <;> cases b <;> cases j <;> rfl
  exact Bool.noConfusion (hit.symm.trans no)

/-- Count physical slots, including silence. In either order there is
only one slot at which both eligible senders first can be represented. -/
def lastNeeded (b : Bool) : Nat := if b then 2 else 3

private theorem reachesBoth (b : Bool) (j : Nat) :
    fullPoll ((schedule b).take j) = true ↔ lastNeeded b ≤ j := by
  by_cases early : j < 4
  · have small : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases small with rfl|rfl|rfl|rfl <;> cases b <;> decide
  obtain ⟨u,rfl⟩ : ∃ u, j = u+4 := ⟨j-4,by omega⟩
  cases b <;> exact iff_of_true rfl (by unfold lastNeeded;split <;> omega)

/-- Conditional on success on one order, the *first* successful slot is
fixed. No account is taken of whether another order would succeed. -/
theorem firstSlot {r : Round} {R : List Round} {i : Voter} {C : Team Nat}
    {k delay j : Nat} {b : Bool} (ok : passed r R i C k delay b j) (m : Nat) :
    passed r R i C k delay b m ↔ lastNeeded b ≤ m := by
  let L := Shared.prior ++ (r::R).flatMap script
  have no := (afterMark ok).1
  have eq : stamp origin (fun _ => Shared.fresh) L = some (finish r) := by
    exact (whenMarked r R).trans (if_neg no)
  have atEach (a : Nat) :
      passed r R i C k delay b a ↔
        (lastNeeded b ≤ a ∧ finish r + delay - (k+1) < lastIn i b) ∧ C 1 ∧ C 3 := by
    unfold passed
    dsimp only
    rw [throughSlot _ _ L i k delay (a+k) a _ le_rfl,eq,needed,slots,reachesBoth]
  obtain ⟨⟨_,sent⟩,agreed⟩ := (atEach j).mp ok
  rw [atEach,and_iff_left agreed,and_iff_left sent]

/-- The actual post-handoff vote in both original delivery orders,
under an explicit right and channel. A successful vote alone does not
impose a switch on the sites or give any site a new right. -/
theorem inTime (r : Round) (R : List Round) (i : Voter) (C : Team Nat)
    (k delay due : Nat) :
    let s := Shared.prior.foldl act origin
    let μ := recordedAt origin (fun _ => Shared.fresh) Shared.prior
    byDeadline r R i C k delay due ↔
      (∀ E, later s μ (r::R) E) ∧ C 1 ∧ C 3 ∧ k + 3 ≤ due ∧
        finish r + delay ≤ k + i.lastSlot := by
  have small : 1 ≤ i.lastSlot ∧ i.lastSlot ≤ 2 := by cases i <;> decide
  dsimp only [byDeadline]
  rw [reducePoll,lastDelivery]
  have useMark : stamp origin (fun _ => Shared.fresh)
      (Shared.prior ++ (r::R).flatMap script) = firstMark r R := rfl
  rw [useMark,whenMarked,(originalOrder r R).2.2]
  by_cases past : Change.second ∈ r.1
  · rw [if_pos past]
    constructor
    · rintro ⟨_,_,time,early⟩
      change due < i.lastSlot at early
      omega
    exact fun bad => (bad.1 past).elim
  rw [if_neg past,and_iff_right past]
  have fit : finish r + delay - (k+1) < i.lastSlot ↔
      finish r + delay ≤ k + i.lastSlot := by omega
  exact and_congr_right' (and_congr_right' (and_congr_right' fit))

/-- The same opening time works on every run for which any opening
could work. The extra one or two beats cannot be saved even with
advance knowledge of the first report. -/
theorem commonOpening (r : Round) (R : List Round) (i : Voter) (C : Team Nat)
    (delay due : Nat) :
    let s := Shared.prior.foldl act origin
    let μ := recordedAt origin (fun _ => Shared.fresh) Shared.prior
    let atSlot := fun k => byDeadline r R i C k delay due
    ((∃ k, atSlot k) ↔ atSlot (due-3)) ∧
    (atSlot (due-3) ↔ (∀ E, later s μ (r::R) E) ∧ C 1 ∧ C 3 ∧
        finish r + delay + (3-i.lastSlot) ≤ due) := by
  have bound : 1 ≤ i.lastSlot ∧ i.lastSlot ≤ 2 := by cases i <;> decide
  have positive : 21 ≤ finish r := by unfold finish;omega
  dsimp only
  constructor
  · constructor
    · rintro ⟨k,ok⟩
      obtain ⟨ready,one,three,room,delivered⟩ := (inTime ..).mp ok
      exact (inTime ..).mpr ⟨ready,one,three,by omega,by omega⟩
    exact fun good => ⟨_,good⟩
  apply Iff.trans (inTime r R i C (due-3) delay due)
  have time : due - 3 + 3 ≤ due ∧ finish r + delay ≤ due - 3 + i.lastSlot ↔
      finish r + delay + (3-i.lastSlot) ≤ due := by omega
  rw [time]

end Receipt
end ContinuationChoice.Encounter.Field.Renew.Together
