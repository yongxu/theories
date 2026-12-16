import FourSites

/-!
# A supply can be rebuilt from the remnant without inserting a site

A charged round permits any reversible change of positions before
voting. Even this much power cannot suffice in one round. Two swaps
of the same pair suffice. The two lit sites moved need not be the
same site at different times.
-/
namespace ReturnFuel.Rebuild

open Dao.Core.LocalRegeneration
open FixedContact (small)
open Seed (Few)

def flipAt (i : Int) : Int := if i = -10 then -8 else if i = -8 then -10 else i
def swing (s : State) : State := fun i => s (flipAt i)

theorem undo (i : Int) : flipAt (flipAt i) = i := by
  unfold flipAt
  split <;> split <;> first | omega | split <;> omega

def middle := sites [-10,-7,-3,0]
def poised := sites [-9,-8,-5,-2,-1]

/-- A waiting round can precede or follow any number of paid rounds.
The lower bound allows moving several sites together and arbitrarily far. -/
inductive Route (s : State) : Nat → State → Prop where
  | beginAt : Route s 0 s
  | wait {n u} : Route s n u → Route s n (step u)
  | reassign {n u} (f g : Int → Int) (one : ∀ i, f (g i) = i) (two : ∀ i, g (f i) = i) :
    Route s n u → Route s (n+1) (step (fun i => u (f i)))

private theorem fewAfter {s : State} (h : Few 4 s) (f g : Int → Int)
    (one : ∀ i, f (g i) = i) (two : ∀ i, g (f i) = i) : Few 4 (fun i => s (f i)) := by
  obtain ⟨xs,len,w⟩ := h
  refine ⟨xs.map g,by simpa using len,fun i => ?_⟩
  apply Bool.eq_iff_iff.mpr
  dsimp only
  rw [w (f i)]
  simp only [sites,List.contains_iff_mem,List.mem_map]
  exact ⟨fun m => ⟨f i,m,two i⟩,fun ⟨j,m,e⟩ => by rw [← e,one]; exact m⟩

theorem darkStep (b : Bool) : Same (step (small b false)) (small (!b) false) := by
  cases b <;> refine checked rfl ?_ <;> intro n <;> match n with | 0 | _+1 => rfl

private theorem unmoved {n : Nat} {b : Bool} {s : State}
    (r : Route (small b false) n s) (free : n = 0) : ∃ p, Same s (small p false) := by
  induction r with
  | beginAt => exact ⟨b,fun _ => rfl⟩
  | wait _ ih =>
    obtain ⟨p,q⟩ := ih free
    exact ⟨!p,q.step.trans (darkStep p)⟩
  | reassign => contradiction

private theorem tiny {b : Bool} {s : State} (h : Same s (small b false)) : Few 4 s := by
  cases b <;> exact ⟨_,by decide,h⟩

private theorem lastPlacement {n : Nat} {b : Bool} {s : State}
    (r : Route (small b false) n s) (low : n < 2) :
    ∃ z t, Few 4 z ∧ Same (evolve z t) s := by
  induction r with
  | beginAt => exact ⟨_,0,tiny (fun _ => rfl),fun _ => rfl⟩
  | wait _ ih =>
    obtain ⟨z,t,k,q⟩ := ih low
    exact ⟨z,t+1,k,q.step⟩
  | reassign f g one two r _ =>
    obtain ⟨p,q⟩ := unmoved r (by omega)
    exact ⟨_,1,fewAfter (tiny q) f g one two,fun _ => rfl⟩

theorem atLeastTwo {n : Nat} {b : Bool} {s : State} {q : Bool → State} (p : Bool)
    (h : LeastSupply.Supplies q) (r : Route (small b false) n s) (goal : Same s (q p)) :
    2 ≤ n := by
  by_cases enough : 2 ≤ n
  · exact enough
  obtain ⟨z,t,k,v⟩ := lastPlacement r (by omega)
  exact False.elim (Seed.noSupply k t h p (v.trans goal))

theorem forth : Same (step (swing (small true false))) middle :=
  checked rfl (fun _ => rfl)

theorem pause : Same (step middle) poised := checked rfl (fun _ => rfl)

theorem back : Same (step (swing poised)) (small false true) :=
  checked rfl (fun _ => rfl)

theorem directions :
    small true false (-10) = true ∧ small true false (-8) = false ∧
    poised (-10) = false ∧ poised (-8) = true := ⟨rfl,rfl,rfl,rfl⟩

theorem swings {s t : State} (h : Same s t) : Same (swing s) (swing t) :=
  fun i => h (flipAt i)

def rebuild (s : State) := step (swing (step (step (swing s))))

theorem rebuilt : Same (rebuild (small true false)) (small false true) :=
  (swings (forth.step.trans pause)).step.trans back

theorem two (b : Bool) :
    ∃ s, Route (small b false) 2 s ∧ Same s (small false true) := by
  have start : Route (small b false) 0 (small true false) := by
    cases b
    · rw [← show step (small false false) = small true false from funext (darkStep false)]
      exact .wait .beginAt
    · exact .beginAt
  exact ⟨_,.reassign flipAt flipAt undo undo
    (.wait (.reassign flipAt flipAt undo undo start)),rebuilt⟩

theorem exactCost (b : Bool) (budget : Nat) :
    (∃ n s q p, n ≤ budget ∧ Route (small b false) n s ∧
       LeastSupply.Supplies q ∧ Same s (q p)) ↔ 2 ≤ budget := by
  constructor
  · rintro ⟨_,_,_,p,h,r,u,v⟩
    exact Nat.le_trans (atLeastTwo p u r v) h
  · intro h
    obtain ⟨s,r,v⟩ := two b
    exact ⟨2,s,_,false,h,r,LeastSupply.enough,v⟩

/-- Suppress just the return swing. Both original outlets are lit at
the due tick. One more unforced vote already creates a growing triple. -/
theorem missedReturn :
    step poised (-7) = true ∧ step poised (-4) = true ∧
    ¬ Same (step poised) (small false true) ∧
    ∀ n, TripleGrowth.Solid (evolve (step (step poised)) n)
      (-6 - (n:Int)) (-4 + (n:Int)) := by
  refine ⟨rfl,rfl,fun e => Bool.noConfusion (e (-11)),fun n => ?_⟩
  apply TripleGrowth.grows
  intro i l r
  rcases (show i = -6 ∨ i = -5 ∨ i = -4 by omega) with rfl | rfl | rfl <;> rfl

#print axioms undo
#print axioms exactCost
#print axioms directions
#print axioms rebuilt
#print axioms missedReturn

end ReturnFuel.Rebuild
