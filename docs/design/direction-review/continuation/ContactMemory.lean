import OneMoreCall
import PortDelivery
import LocalDecision

/-!
A signal is written by a successful encounter. Both sites begin in the same
state. The attempt that reads a signal is itself a material change, and so
is a reply. No field contains a phase, a name, a desired product or a clock.
-/
set_option autoImplicit false
namespace ContinuationChoice.Encounter
open Composite ChoiceTests

structure Memory where
  odd : Bool
  last : Bool
  deriving DecidableEq

def empty : Memory := ⟨false,false⟩

structure Scene (G : Type) where
  stock : State G
  cell : G → Memory

variable {G : Type} [Group G] [DecidableEq G] {x y : G} {s : Scene G}

def Scene.start (t : State G) : Scene G := ⟨t,fun _ => empty⟩

/-- First send the old bit, then invert it. The receiver keeps only the
new arrival. A disappearing or newly created product has no old memory. -/
def touch (s : Scene G) (p : Call G) : Scene G where
  stock := step s.stock p.1 p.2
  cell := fun i =>
    if enabled s.stock p.1 p.2 then
      if i = p.1 then ⟨!(s.cell i).odd,(s.cell i).last⟩ else
      if i = p.2 then ⟨(s.cell i).odd,(s.cell p.1).odd⟩ else
      if i = p.1*p.2 then empty else s.cell i
    else s.cell i

/-- The two bits available to the receiver on success, before overwrite. -/
def input (s : Scene G) (p : Call G) : Bool × Bool := ((s.cell p.2).last,(s.cell p.1).odd)

def fires (s : Scene G) (p : Call G) :=
  decide (enabled s.stock p.1 p.2) && (input s p).1 && (input s p).2

/-- The only extra authority in the response is to repeat this same
ordered encounter once. Below we check the reply is quiet in its turn. -/
def respond (s : Scene G) (p : Call G) :=
  if fires s p then touch (touch s p) p else touch s p

def evolves (s : Scene G) (L : Script G) := L.foldl touch s

def silent (s : Scene G) : Script G → Bool
  | [] => true
  | p::ps => !fires s p && silent (touch s p) ps

theorem genuine (s : Scene G) (L : Script G) :
    (evolves s L).stock = run s.stock L := by
  induction L generalizing s with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨x,y⟩ := p
    exact ih _

theorem quietRun {L : Script G} (ok : silent s L = true) :
    L.foldl respond s = evolves s L := by
  induction L generalizing s with
  | nil => rfl
  | cons p ps ih =>
    simp only [silent,Bool.and_eq_true,Bool.not_eq_true'] at ok
    rw [List.foldl_cons,respond,if_neg (by simp [ok.1])]
    exact ih ok.2

theorem sent (on : enabled s.stock x y) :
    (touch s (x,y)).cell x = ⟨!(s.cell x).odd,(s.cell x).last⟩ := by simp [touch,on]

theorem received (on : enabled s.stock x y) :
    (touch s (x,y)).cell y = ⟨(s.cell y).odd,(s.cell x).odd⟩ := by
  have ne : y ≠ x := fun e => on.2.2 (by rw [e])
  simp [touch,on,ne]

theorem away (s : Scene G) (i : G) (l : i ≠ x) (r : i ≠ y) (p : i ≠ x*y) :
    (touch s (x,y)).cell i = s.cell i := by simp [touch,l,r,p]

theorem oneReply (yes : fires s (x,y) = true) : fires (touch s (x,y)) (x,y) = false := by
  simp only [fires,input,Bool.and_eq_true,decide_eq_true_eq] at yes
  simp [fires,input,sent yes.1.1,yes.2]

theorem executed (s : Scene G) (x y : G) :
    (respond s (x,y)).stock = result s.stock x y (fires s (x,y)) := by
  unfold respond result
  split <;> rfl

/-- Local evidence may be ordered by tests that must remain usable. This
ties the material obligation directly to the earlier choice-record test. -/
theorem localRule {H X T : Type} (start : H → Scene G) (view : H → X)
    (tests : X → T → Prop) (on : ∀ h, enabled (start h).stock x y) :
    (∃ π, keeps tests π ∧ ∀ h, ∀ b : Bool, (b = true ↔ π (view h)) →
      both 1 (start h).stock x y b) ↔
    ∀ h k, x*y ∈ (start h).stock → x*y ∉ (start k).stock →
      Accounts tests (strict (view h) (view k)) := by
  let yes := fun u => ∃ h, x*y ∈ (start h).stock ∧ view h = u
  let no := fun u => ∃ h, x*y ∉ (start h).stock ∧ view h = u
  have can := rule tests yes no
  constructor
  · rintro ⟨π,rise,ok⟩ h k p q
    have verdict (j : H) : π (view j) ↔ x*y ∈ (start j).stock := by
      classical
      simpa using (criterion (on j) _).mp (ok j (decide (π (view j))) (by simp))
    exact pair.mpr fun le => q ((verdict k).mp (rise _ _ le ((verdict h).mpr p)))
  · intro all
    obtain ⟨π,rise,use,stop⟩ := can.mpr (by
      rintro _ _ ⟨h,p,rfl⟩ ⟨k,q,rfl⟩
      exact all h k p q)
    refine ⟨π,rise,fun h b hb => (criterion (on h) b).mpr (hb.trans ?_)⟩
    exact ⟨fun p => Classical.byContradiction fun q => stop _ ⟨h,q,rfl⟩ p,
      fun p => use _ ⟨h,p,rfl⟩⟩

/-- Even a controller choosing the next pair with full state information
has to materialize every signal in this channel by an actual contact. -/
def lab (G : Type) [Group G] [DecidableEq G] : Relay.Lab (Scene G) :=
  fun F => ∀ s, ∃ p, F s = touch s p

theorem oneContact (p : Call G) : Relay.Run (lab G) 1 (fun s => touch s p) :=
  Relay.Run.single (fun _ => ⟨p,rfl⟩)

theorem shortSilent {n : Nat} {F : Scene G → Scene G} (r : Relay.Run (lab G) n F)
    (short : n < 2) (back : (F s).stock = s.stock) : F s = s := by
  have atZero {f : Scene G → Scene G} (z : Relay.Run (lab G) 0 f) : f = id := by
    cases z
    rfl
  cases r with
  | empty => rfl
  | @rest m f h =>
    have h0 : m = 0 := by omega
    subst m
    rw [atZero h]
    rfl
  | @next m f g h use =>
    have h0 : m = 0 := by omega
    subst m
    rw [atZero h] at back ⊢
    obtain ⟨⟨i,j⟩,eq⟩ := use s
    change (g s).stock = s.stock at back
    change g s = s
    rw [eq] at back ⊢
    change step s.stock i j = s.stock at back
    have off : ¬ enabled s.stock i j := fun on => ((Composite.forced on).mp rfl).1 back
    simp [touch,step,off]

end ContinuationChoice.Encounter
