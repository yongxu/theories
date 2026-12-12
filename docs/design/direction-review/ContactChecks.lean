import CarryContact

/-! # What would distinguish this rule from a lucky answer? -/
namespace ContactChecks

open Dao.Core.LocalRegeneration EncounterTrace EncounterRenewal LearnContact CarryContact

def photo (s : State) := (right s, s 3)
def pair (s : State) (a : Bool) := (photo s, photo (move s a))
def target (s : State) (a : Bool) := right (hit (move s a))

/-- The event code is a receipt from the actuator, not a measurement
derived from the two photos. Which pairs become ambiguous if it is lost? -/
def ambiguous (s : State) (a : Bool) :=
  ∃ t b, onLine t ∧ pair s a = pair t b ∧ target s a ≠ target t b

private theorem value {s : State} (h : onLine s) (a : Bool) :
    target s a = ((s 3 && !a) || move s a 3) := by
  have eq := (bootIff h a false).symm.trans (formula false (view false s a))
  exact eq.trans (by cases a <;> rfl)

theorem missingEvent {s : State} (h : onLine s) (a : Bool) :
    ambiguous s a ↔ s 3 = true := by
  constructor
  · rintro ⟨t,b,ht,eq,ne⟩
    have before : s 3 = t 3 := congrArg (fun z => z.1.2) eq
    have after : move s a 3 = move t b 3 := congrArg (fun z => z.2.2) eq
    cases old : s 3 with
    | true => rfl
    | false =>
      apply False.elim (ne _)
      rw [value h,value ht,← before,old,after]
      rfl
  · intro lit
    refine ⟨s,!a,h,?_⟩
    rw [value h,value h,lit]
    obtain ⟨k,p,u⟩ := h
    have i := closed u a
    have j := closed u (!a)
    unfold pair photo right
    rw [i 1,i 2,i 3,j 1,j 2,j 3]
    rw [u 3] at lit
    cases k <;> cases p <;> cases a <;> first | contradiction | exact ⟨rfl, Bool.noConfusion⟩

/-- Hold out both signs. These one-tick intervals start with the side
lit, unlike every training interval of the second fit. -/
def query (f a : Bool) :=
  frame f (step (fresh true)) (boot f (fresh true) false) (a,0)

private theorem queryEq (f a : Bool) :
    query f a = (true,true,a ^^ f,true,false,true) := by
  have u : Same (fresh true) (line .new true) := fun _ => rfl
  have i : Same (step (fresh true)) (line .new false) := closed u false
  have j := closed i a
  have k : Same (hit (step (fresh true))) (line .marked true) := closed i true
  unfold query frame panel
  rw [bootIff (s := fresh true) ⟨_,_,u⟩]
  change (right (step (fresh true)),step (fresh true) 3,a ^^ f,
    right (move (step (fresh true)) a),move (step (fresh true)) a 3,
    right (hit (step (fresh true)))) = _
  unfold right
  rw [i 1,i 2,i 3,j 1,j 2,j 3,k 1,k 2]
  cases a <;> rfl

theorem withheldBoth (f a : Bool) :
    (records f).any (fun r => r.1 == query f a) = false ∧
    predict (memory f) (query f a) = !a ∧ target (step (fresh true)) a = !a := by
  have i : Same (step (fresh true)) (line .new false) := (cycles true).1
  have h : onLine (step (fresh true)) := ⟨_,_,i⟩
  rw [queryEq,receipts,memEq,value h,i 3,(closed i a) 3]
  cases a <;> cases f <;> exact ⟨rfl,rfl,rfl⟩

/-- Same visible input, opposite real outcomes. Swap only the learned
rule and the prediction on this input also reverses. -/
theorem transplant :
    query false false = query true true ∧
    target (step (fresh true)) false ≠ target (step (fresh true)) true ∧
    predict (memory false) (query false false) ≠ predict (memory true) (query false false) := by
  have eq : query false false = query true true := by rw [queryEq,queryEq]; rfl
  have l := (withheldBoth false false).2
  have r := (withheldBoth true true).2
  refine ⟨eq, ?_, ?_⟩
  · rw [l.2,r.2]; exact Bool.noConfusion
  · rw [l.1,eq,r.1]; exact Bool.noConfusion

/-- Even a rule retaining no more than n raw frames can be too short.
Here every subsequent observation comes after two quiet ticks. -/
private theorem even {s : State} {k : Level} {p : Bool} (h : Same s (line k p)) (n : Nat) :
    Same (evolve s (2*n)) (line k p) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Nat.mul_succ]
    have rep := closed (closed ih false) false
    rw [Bool.not_not] at rep
    exact rep

theorem lostPrefix (n : Nat) :
    let x := evolve (step (fresh false)) (2*n)
    let y := evolve (step (once false)) (2*n)
    photo x = photo y ∧ right (hit x) = true ∧ right (hit y) = false := by
  have x := even (k := .new) (p := true) (s := step (fresh false)) (cycles false).1 n
  have y := even (k := .marked) (p := true) (s := step (once false)) (cycles false).2.1 n
  have a : Same (hit _) _ := closed x true
  have b : Same (hit _) _ := closed y true
  dsimp only
  unfold photo right
  rw [x 1,x 2,x 3,y 1,y 2,y 3,a 1,a 2,b 1,b 2]
  exact ⟨rfl,rfl,rfl⟩

/-- Return the fitted answer to the other session's actual two lines.
One quiet tick and access to site 3 on the routed line are required. -/
def passive (f : Bool) (s : State) := !(boot f s false)

theorem sameSignal (f : Bool) (phaseAt : Bool → Bool) (first : Bool)
    (past : List (Option Bool)) (i : Bool) :
    passive f ((past.foldl tick (start phaseAt first)) i) = signal phaseAt first past i := by
  rw [recurrent]
  obtain ⟨p,h⟩ := ready phaseAt first past i
  suffices ∀ (s : State) (m : Bool), Same s (base m p) → passive f s = m from this _ _ h
  intro s m h
  have u : Same s (line (if m then .marked else .new) p) := by cases m <;> exact h
  have j := closed (closed u false) true
  unfold passive
  rw [bootIff (s := s) ⟨_,_,u⟩]
  change Same (hit (move s false)) _ at j
  unfold right
  rw [j 1,j 2]
  cases m <;> cases p <;> rfl

/-- A missing event receipt, also with no elapsed-time reading. We allow
different durations, but demand a collision from the VERY SAME start. -/
def lost (s : State) (g : GapStep) :=
  ∃ h, photo (travel s g) = photo (travel s h) ∧
       right (hit (travel s g)) ≠ right (hit (travel s h))

private theorem outcome {s : State} {z : Bool} (u : good (s,z)) (g : GapStep) :
    right (hit (travel s g)) = (z && !g.1) :=
  (preserves u false g).2.symm.trans (updateRule _ _ _ _)

/-- The combination not seen even after projecting to (prior,event).
XOR agrees on the training set; it fails on a marked line contacted again. -/
def toggle (v : Panel) := readPin v .prior ^^ readPin v .event

theorem fourthCorner :
    let s := step (once false)
    let z := boot false (once false) false
    let g : GapStep := (true,1)
    let test := frame false s z g
    (records false).all (fun r => toggle r.1 == r.2) = true ∧
    (records false).any (fun r =>
      (readPin r.1 .prior == readPin test .prior) &&
      (readPin r.1 .event == readPin test .event)) = false ∧
    toggle test = true ∧ predict (memory false) test = false ∧
    right (hit (travel s g)) = false := by
  have u : onLine (once false) := ⟨.marked,false,fun _ => rfl⟩
  have a : boot false (once false) false = false := by
    have j : Same (hit (move (once false) false)) (line .spent false) :=
      closed (closed (s := once false) (k := .marked) (p := false) (fun _ => rfl) false) true
    rw [bootIff u]
    unfold right
    rw [j 1,j 2]
    rfl
  have b : good (step (once false),false) := by
    rw [← a]
    exact starts u false false
  dsimp only
  rw [receipts,a,updateRule,outcome b]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private theorem afterGap {s : State} (u : onLine s) (g : GapStep) : onLine (travel s g) := by
  obtain ⟨_,_,h⟩ := u
  obtain ⟨_,t⟩ := quiet (closed h g.1) g.2
  exact ⟨_,_,t⟩

private theorem litSide {s : State} (u : onLine s) (h : s 3 = true) : right (hit s) = true := by
  obtain ⟨k,p,t⟩ := u
  have next : Same (hit s) _ := closed t true
  rw [t 3] at h
  unfold right
  rw [next 1,next 2]
  cases k <;> cases p <;> first | contradiction | rfl

private theorem samePhoto {s : State} {k : Level} {p : Bool} (u : Same s (line k p)) :
    photo s = photo (line k p) := by
  unfold photo right
  rw [u 1,u 2,u 3]

theorem whenLost {s : State} {z : Bool} (u : good (s,z)) (g : GapStep) :
    lost s g ↔ z = true ∧ travel s g 3 = false := by
  constructor
  · rintro ⟨h,same,ne⟩
    constructor
    · cases ht : z with
      | true => rfl
      | false => exact False.elim (ne (by rw [outcome u,outcome u,ht]; rfl))
    · cases light : travel s g 3 with
      | false => rfl
      | true =>
        have b : travel s h 3 = true := (congrArg Prod.snd same).symm.trans light
        exact False.elim (ne ((litSide (afterGap u.1 g) light).trans (litSide (afterGap u.1 h) b).symm))
  · rintro ⟨hz,off⟩
    obtain ⟨k,p,t⟩ := u.1
    have stage : k = .new := by
      have lit : right (hit s) = true := u.2.symm.trans hz
      have j : Same (hit s) _ := closed t true
      unfold right at lit
      rw [j 1,j 2] at lit
      cases k <;> cases p <;> first | rfl | contradiction
    subst k
    have observed : photo (travel s g) = (true,false) := by
      obtain ⟨q,j⟩ := quiet (closed t g.1) g.2
      change Same (travel s g) _ at j
      unfold photo right
      rw [off,j 1,j 2]
      cases g.1 <;> cases q <;> rfl
    cases bit : g.1 with
    | false =>
      refine ⟨(true,0),observed.trans ?_,?_⟩
      · have j : Same (travel s (true,0)) (line .marked (!p)) := closed t true
        rw [samePhoto j]
        cases p <;> rfl
      · rw [outcome u,outcome u,bit,hz]
        exact Bool.noConfusion
    | true =>
      refine ⟨(false,if p then 1 else 0),observed.trans ?_,?_⟩
      · have j : Same (travel s (false,if p then 1 else 0)) (line .new true) := by
          cases p
          · exact closed t false
          · exact closed (closed t false) false
        exact (samePhoto j).symm
      · rw [outcome u,outcome u,bit,hz]
        exact Bool.noConfusion

/-- Repair the *estimate* after a lost receipt by one guaranteed quiet tick.
This relies on the same learned initial reader, not on a new inspection oracle. -/
theorem resync {s : State} (u : onLine s) (f : Bool) (g : GapStep) :
    boot f (travel s g) false = right (hit (travel s g)) ∧
    good (beginAt f (travel s g) false) := by
  have v := afterGap u g
  refine ⟨(bootIff v false f).trans ?_, starts v f false⟩
  obtain ⟨k,p,h⟩ := v
  have j : Same (hit (move (travel s g) false)) _ := closed (closed h false) true
  have i : Same (hit (travel s g)) _ := closed h true
  unfold right
  rw [j 1,j 2,i 1,i 2]
  cases k <;> cases p <;> rfl

#print axioms fourthCorner
#print axioms whenLost
#print axioms resync
#print axioms missingEvent
#print axioms withheldBoth
#print axioms transplant
#print axioms lostPrefix
#print axioms sameSignal
end ContactChecks
