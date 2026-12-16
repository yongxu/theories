import AfterProbe

/-!
# One fixed sample cannot do it. Two samples suffice.

Both devices consult the same time-independent Boolean function of the
same sites in the same undisturbed line. It has no memory and cannot
see either device. Only the starting phase of the device may differ.
-/

namespace TwoSites

open Dao.Core.LocalRegeneration (State sites step evolve fire)
open LocalPeriod (History around recenter)
open EncounterTrace (advance)
open CueOrder (Again Law)
open WornPaths Restart AfterProbe SharedCue

private theorem transfer {x y : History} {b : Bool} (neg : Bool)
    (r : ∀ t, x t 0 = (y t 0 != neg)) (a : Again x b) : Again y (b != neg) := by
  have flip (t : Nat) : advance (b != neg) t = (advance b t != neg) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [advance,ih,advance]
      cases advance b t <;> cases neg <;> rfl
  have convert (i : Nat) (d : Bool) (z : CueOrder.pair x i d) : CueOrder.pair y i (d != neg) := by
    unfold CueOrder.pair TrialTimes.Good at z ⊢
    rw [r,r] at z
    revert z
    cases y i 0 <;> cases y (i+1) 0 <;> cases d <;> cases neg <;> decide
  obtain ⟨i,j,f,l,g⟩ := a
  refine ⟨i,j,convert _ _ f,l,?_⟩
  unfold CueOrder.fits
  rw [flip]
  exact convert _ _ g

/-- A memoryless function of one fixed site, including inversion and
constants. The initial line can have infinite support. -/
theorem single (s : State) (i : Int) (f : List Bool → Bool)
    (a : Tested (readout s [i] f) false) (b : Tested (readout s [i] f) true) : False := by
  let y : History := fun t => around i (evolve s t)
  have obey : Law y := fun t j _ _ => recenter (evolve s t) i j
  have h := AfterProbe.twice a
  have k := AfterProbe.twice b
  by_cases c : f [false] = f [true]
  · obtain ⟨j,_,g,_⟩ := h
    have e (m : Nat) : readout s [i] f m 0 = f [true] := by
      change f [evolve s m i] = _
      cases evolve s m i
      · exact c
      · rfl
    have eq := (e _).symm.trans g.1
    have no := (e _).symm.trans g.2
    exact Bool.noConfusion (eq.symm.trans no)
  · have r (t : Nat) : readout s [i] f t 0 = (y t 0 != f [false]) := by
      change f [evolve s t i] = (evolve s t i != f [false])
      revert c
      cases evolve s t i <;> cases f [false] <;> cases f [true] <;> decide
    have one := transfer _ r h
    have two := transfer _ r k
    cases d : f [false] <;> rw [d] at one two
    · exact CueOrder.impossible obey one two
    · exact CueOrder.impossible obey two one

/-! Evaluate a finite cone by rows, without a fourfold recursion tree
or any artificial boundary. Each step loses two sites at each end. -/

private def segment (s : State) (i : Int) : Nat → List Bool
  | 0 => []
  | n+1 => s i :: segment s (i+1) n

private def hd : List Bool → Bool
  | [] => false
  | b::_ => b

private def tl : List Bool → List Bool
  | [] => []
  | _::xs => xs

private def shrink : Nat → List Bool → List Bool
  | 0 => fun _ => []
  | n+1 => fun xs =>
    let z := tl (tl (tl xs))
    fire (hd xs) (hd (tl xs)) (hd z) (hd (tl z)) :: shrink n (tl xs)

private theorem row (s : State) (i : Int) (n : Nat) :
    shrink n (segment s i (n+4)) = segment (step s) (i+1+1) n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have l : fire (s i) (s (i+1)) (s (i+1+1+1)) (s (i+1+1+1+1)) =
        step s (i+1+1) := (recenter s i 2).symm
    have z := congr (congrArg List.cons l) (ih (i+1))
    exact z

private def size : Nat → Nat → Nat
  | 0,n => n
  | t+1,n => size t (n+4)

private def start (i : Int) : Nat → Int
  | 0 => i
  | t+1 => start i t + 1 + 1

private def cone : Nat → Nat → List Bool → List Bool
  | 0,_,r => r
  | t+1,n,r => shrink n (cone t (n+4) r)

private theorem exactCone (s : State) (i : Int) (t n : Nat) :
    cone t n (segment s i (size t n)) = segment (evolve s t) (start i t) n := by
  induction t generalizing n with
  | zero => rfl
  | succ t ih => rw [cone,size,ih,row]; rfl

private def evalSite (s : State) (i : Int) (t : Nat) :=
  hd (cone t 1 (segment s i (size t 1)))

private theorem atSite (s : State) (i : Int) (t : Nat) :
    evolve s t (start i t) = evalSite s i t := by
  unfold evalSite
  rw [exactCone]
  rfl

def seed := sites [-2,-1,29,30,31]

private def unequal (xs : List Bool) := hd xs != hd (tl xs)

def common := readout seed [0,19] unequal

private theorem point (t : Nat) (l r : Int) (a b : Bool)
    (i : start l t = 0) (j : start r t = 19)
    (d : evalSite seed l t = a ∧ evalSite seed r t = b) :
    common t 0 = (a != b) := by
  have x := atSite seed l t
  have y := atSite seed r t
  rw [i,d.1] at x
  rw [j,d.2] at y
  change (evolve seed t 0 != evolve seed t 19) = _
  rw [x,y]

/- At t=10 the propagation front has reached site 19. The other
device, which just missed at t=8, must nevertheless wait until t=12. -/
set_option maxRecDepth 8000 in
theorem readings :
    CueOrder.pair common 0 true ∧ common 4 0 = false ∧
    CueOrder.pair common 8 true ∧ CueOrder.pair common 10 false ∧
    CueOrder.pair common 12 false ∧ CueOrder.pair common 20 false := by
  exact ⟨⟨point 0 0 19 false false rfl rfl (by decide +kernel),
    point 1 (-2) 17 true false rfl rfl (by decide +kernel)⟩,
    point 4 (-8) 11 false false rfl rfl (by decide +kernel),
    ⟨point 8 (-16) 3 false false rfl rfl (by decide +kernel),
    point 9 (-18) 1 true false rfl rfl (by decide +kernel)⟩,
    ⟨point 10 (-20) (-1) false true rfl rfl (by decide +kernel),
    point 11 (-22) (-3) true true rfl rfl (by decide +kernel)⟩,
    ⟨point 12 (-24) (-5) false true rfl rfl (by decide +kernel),
    point 13 (-26) (-7) true true rfl rfl (by decide +kernel)⟩,
    ⟨point 20 (-40) (-21) false true rfl rfl (by decide +kernel),
    point 21 (-42) (-23) true true rfl rfl (by decide +kernel)⟩⟩

theorem both {u : Device} {b : Bool} (h : Ready u b) :
    First common u (if b then 2 else 14) b := by
  obtain ⟨a,m,d,_,g,q⟩ := readings
  cases b
  · let c := signal common 0
    have z : Ready (run u c 0) false := h
    have r4 := (short c 0 z a.1).2.2.2.2
    have r8 := (short c 4 r4 m).2.2.2.2
    have r12 := (short c 8 r8 d.1).2.2.2.2
    exact eight (t := 12) h r12 g q
  · exact eight (t := 0) h h a d

#print axioms single
#print axioms readings
#print axioms both

end TwoSites
