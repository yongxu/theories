import LearnStops
import RouteConcern
import PhaseReading

/-!
# A sharp obstruction at the next size

An odd cycle prevents a two-coloring. The finite learner recovers
a working pair of goals with five codes even though a static ranking
of the *same* codes is impossible. The witness has no hidden history
or exceptional rule at the start.
-/
set_option autoImplicit false
namespace OddCycle

open Intrinsic Intrinsic.System Possibility Ongoing Fulfillment CommonOrigin Beforehand
open Prospective ReadingRoute OnlineReading PhaseReading CycleEvidence LearnStops

abbrev Point := Bool × Fin 3

def inc (i : Fin 3) : Fin 3 := i + 1

def world : System Point where
  root := (true,0)
  step x y := x.1 = true ∧ y.2 = inc x.2

def slot : Nat → Fin 3
  | 0 => 0
  | n+1 => inc (slot n)

def go (n : Nat) : Point := (true,slot n)
def stop (n : Nat) : Point := (false,slot (n+1))

def route : Sequence world where
  atTime := go
  step _ := ⟨rfl,rfl⟩
  reject n x := x = stop n
  available _ _ h := h.symm ▸ And.intro rfl rfl

theorem bit : Signal world Prod.fst :=
  fun x => ⟨fun h => ⟨(false,inc x.2),h,rfl⟩,fun ⟨_,e⟩ => e.1⟩

theorem recorded : RecordsStops world.root route := by
  refine ⟨rfl,?_⟩
  rintro n ⟨b,k⟩
  constructor
  · intro h
    change (b,k) = stop n at h
    have same : b = false ∧ k = slot (n+1) := Prod.mk.inj h
    exact ⟨⟨rfl,same.2⟩,fun l => Bool.false_ne_true (same.1.symm.trans ((bit _).mpr l))⟩
  · rintro ⟨e,d⟩
    have no : b = false := Bool.eq_false_iff.mpr fun h => d ((bit _).mp h)
    exact Prod.ext no e.2

theorem offer : CanEnd route :=
  fun n => ⟨stop n,(recorded.2 _ _).mp rfl⟩

theorem rooted (x : Point) : world.Reach (route.atTime 0) x := by
  obtain ⟨b,i⟩ := x
  have split : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases split with rfl|rfl|rfl
  · exact (Ongoing.later route (Nat.zero_le 2)).tail ⟨rfl,rfl⟩
  · exact .ofStep ⟨rfl,rfl⟩
  · exact (Ongoing.later route (Nat.zero_le 1)).tail ⟨rfl,rfl⟩

def label (last : Fin 5) (x : Point) : Fin 5 :=
  if x.1 then ⟨x.2.val,by omega⟩
  else if x.2 = 0 then last else if x.2 = 1 then 3 else 4

abbrev value := label 0

def readSlot (u : Fin 5) : Fin 3 := ⟨u.val % 3,Nat.mod_lt _ (by decide)⟩

theorem updates (last : Fin 5) : Updates world Prod.fst (label last) := by
  refine ⟨fun u b => label last (b,inc (readSlot u)),?_⟩
  intro x y e
  have back : readSlot (label last x) = x.2 := by
    unfold label
    rw [if_pos e.1]
    exact Fin.ext (Nat.mod_eq_of_lt x.2.isLt)
  dsimp only
  rw [back,← e.2]

def onLive (i : Nat) := value (go i)
def onStop (i : Nat) := value (stop i)

theorem data (N : Nat) : Window route value onLive onStop N :=
  ⟨fun _ _ => rfl,fun _ _ => ⟨_,rfl,rfl⟩⟩

theorem readThree : learn onLive onStop 3 = some (some (3,4)) := by decide

theorem recovered :
    Fits route value (fun p => p = Class value 3 ∨ p = Class value 4) :=
  LearnStops.explains bit (updates 0) (data _) recorded offer rooted readThree

theorem noStatic : ¬ Concern.Fits value (RouteConcern.history route) :=
  RouteConcern.conflict route (n := 2) (x := stop 2) rfl rfl

theorem noFlip : ¬ ∃ c, Flips world c := by
  rintro ⟨c,h⟩
  have a := h (route.step 0)
  have b := h (route.step 1)
  have d : c (go 2) ≠ c (go 0) := h (x := go 2) (y := go 0) ⟨rfl,rfl⟩
  exact (ForcedPhase.sameSide _ _ (c (go 2)) a).elim (Ne.symm d) b

theorem minimum :
    States route Prod.fst 5 ∧ ∀ k, States route Prod.fst k → 5 ≤ k := by
  refine ⟨⟨value,updates 0,_,recovered⟩,?_⟩
  intro k h
  have le := lower route bit recorded offer h
  have ne : k ≠ 4 := by
    rintro rfl
    exact noFlip ((optimalIff rooted bit recorded offer).1.mp h)
  omega

/-- Same physical run. The single live/stop bit works as a current
ranking and fails as a language for ends. The five codes do the
opposite. The ranking by attainable sets remains available. -/
theorem bothWays :
    (Concern.Fits Prod.fst (RouteConcern.history route) ∧ ¬ Possible route Prod.fst) ∧
    (¬ Concern.Fits value (RouteConcern.history route) ∧ Possible route value) :=
  ⟨RouteConcern.oneBit route recorded bit (i := 0) (x := stop 0) rfl,noStatic,_,recovered⟩

/-- The reverse failure is caused by a specific identification, not
by the number five. Change only the code of (false,0). The same
learner still succeeds and a static ranking now works too. -/
theorem relabel :
    Updates world Prod.fst (label 3) ∧ Possible route (label 3) ∧
      Concern.Fits (label 3) (RouteConcern.history route) := by
  have data' : Window route (label 3) (fun i => label 3 (go i)) (fun i => label 3 (stop i)) 3 :=
    ⟨fun _ _ => rfl,fun _ _ => ⟨_,rfl,rfl⟩⟩
  have learned : learn (fun i => label 3 (go i)) (fun i => label 3 (stop i)) 3 =
      some (some (3,4)) := by decide
  refine ⟨updates 3,⟨_,LearnStops.explains bit (updates 3) data' recorded offer rooted learned⟩,?_⟩
  let read := fun x : Fin 5 => decide (x.val < 3)
  have sees : ∀ x : Point, read (label 3 x) = x.1 := by
    rintro ⟨b,i⟩
    have split : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases split with rfl|rfl|rfl <;> cases b <;> decide
  obtain ⟨order,ok,h⟩ := bothWays.1.1
  refine ⟨fun u v => order (read u) (read v),
    ⟨fun _ => ok.refl _,fun e d => ok.chain e d⟩,?_⟩
  intro o m
  exact ⟨fun x p y a => by dsimp only; rw [sees x,sees y]; exact (h o m).1 x p y a,
    fun x d win => (h o m).2 x d fun y a => by rw [← sees x,← sees y]; exact win y a⟩

#print axioms bit
#print axioms recorded
#print axioms offer
#print axioms rooted
#print axioms updates
#print axioms data
#print axioms readThree
#print axioms recovered
#print axioms noStatic
#print axioms noFlip
#print axioms minimum
#print axioms bothWays
#print axioms relabel

end OddCycle
