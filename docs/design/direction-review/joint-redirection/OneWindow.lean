import Actuation
import Window

/-!
One voting window with a separate overall completion budget. A schedule consumes one tick
per notice slot even when the sender is silent. The first expiry closes
this opportunity forever. The first passing prefix starts an actual
repair. A later voting expiry does not interrupt work already authorized.
The remaining overall budget determines which response can be installed.
-/
set_option autoImplicit false
namespace JointDecision.OneWindow
open Actuation Deadline Concern.Reaction
open RosterRevoke JointPracticeContinuation

variable {E S T : Type} {D : Intrinsic.System S} {a : E → S} {x y : S}
  {old : Memory} {z : Pulses} {job : Job} {cost : Nat}

/-- Both terminal results occur only at reachable states. What will be
requested is not available to the terminal reaction or the installer. -/
def meets (D : Intrinsic.System S) (a : E → S) (x y : S) (r : E → Prop)
    (z : Pulses) (m : Memory) :=
  yields x y z m (fun s => D.Reach x s ∧ viable D a x y r s)

theorem world (h : Critical D a x y) (xy : D.step x y)
    (r : E → Prop) (m : Memory) :
    meets D a x y r z m ↔ (full r ∧ opens z m) ∨ (¬ full r ∧ closed z m) := by
  rw [← outcome h r z m]
  constructor
  · rintro ⟨act,both⟩
    exact ⟨act,fun b => (both b).imp (fun p => ⟨p.1,p.2.2⟩) (fun p => ⟨p.1,p.2.2⟩)⟩
  · rintro ⟨act,both⟩
    have left (b : Bool) : D.Reach x (if b then x else y) := by
      cases b
      · exact .ofStep xy
      · exact .refl _
    have right (b : Bool) : D.Reach x (if b then y else x) := by
      cases b
      · exact .refl _
      · exact .ofStep xy
    exact ⟨act,fun b => (both b).imp (fun p => ⟨p.1,left b,p.2⟩)
      (fun p => ⟨p.1,right b,p.2⟩)⟩

abbrev Signal (E T : Type) := (E → Prop) → T → Nat → Prop

def delivers (D : Intrinsic.System S) (a : E → S) (x y : S)
    (old : Memory) (z : Pulses) (job : Job) (m : Memory) (due : Nat) (fire : Signal E T) :=
  ∀ r t,
    ((∀ j, j ≤ due → ¬ fire r t j) → meets D a x y r z old) ∧
    (∀ j, j ≤ due → firstAt (fire r t) j → job (due-j) m ∧ meets D a x y r z m)

/-- No late false positives. In a positive case the remaining time has
to pay for a real response, under every admissible schedule. -/
def prompt (cost due : Nat) (fire : Signal E T) :=
  (∀ r t j, j ≤ due → fire r t j → full r) ∧
  ∀ r, full r → ∀ t, ∃ j, j + cost ≤ due ∧ fire r t j

/-- The alternate trace is chosen *before* the deadline, signal,
requests and schedules. Even allowing a different trace for each
deadline or signal cannot improve this bound. -/
theorem uniform (h : Critical D a x y) (xy : D.step x y) (start : closed z old)
    (more : ∀ {i j m}, i ≤ j → job i m → job j m)
    (price : ∀ t, Actuation.possible job z t ↔ cost ≤ t) :
    ∃ backup, job cost backup ∧ opens z backup ∧
      ∀ (T : Type) [Nonempty T] (due : Nat) (fire : Signal E T),
        (prompt cost due fire → delivers D a x y old z job backup due fire) ∧
        ((∃ m, delivers D a x y old z job m due fire) → prompt cost due fire) := by
  obtain ⟨backup,cheap,open'⟩ := (price cost).mpr (Nat.le_refl _)
  refine ⟨backup,cheap,open',?_⟩
  intro T inhabited due fire
  constructor
  · rintro ⟨sound,live⟩ r t
    constructor
    · intro quiet
      refine (world h xy ..).mpr (.inr ⟨fun all => ?_,start⟩)
      obtain ⟨j,le,hit⟩ := live r all t
      exact quiet j (by omega) hit
    · intro j le first
      have yes := sound r t j le first.1
      obtain ⟨i,early,hit⟩ := live r yes t
      have before := first.2 i hit
      exact ⟨more (by omega) cheap,(world h xy ..).mpr (.inl ⟨yes,open'⟩)⟩
  · rintro ⟨m,run⟩
    have needed (r : E → Prop) (all : full r) (t : T) :
        ∃ j, j + cost ≤ due ∧ fire r t j ∧ opens z m := by
      have hit : ∃ i, i ≤ due ∧ fire r t i := by
        apply Classical.byContradiction
        intro no
        have ok := (world h xy ..).mp ((run r t).1 fun i le yes => no ⟨i,le,yes⟩)
        exact incompatible (ok.resolve_right (fun p => p.1 all)).2 start
      obtain ⟨i,le,yes⟩ := hit
      obtain ⟨j,first⟩ := firstHit yes
      have finish := Nat.le_trans (first.2 i yes) le
      obtain ⟨installed,ok⟩ := (run r t).2 j finish first
      have good := ((world h xy ..).mp ok |>.resolve_right (fun p => p.1 all)).2
      have paid := (price _).mp ⟨m,installed,good⟩
      exact ⟨j,by omega,first.1,good⟩
    obtain ⟨t⟩ := inhabited
    obtain ⟨_,_,_,up⟩ := needed (fun _ => True) (fun _ => trivial) t
    constructor
    · intro r u i le yes
      obtain ⟨j,first⟩ := firstHit yes
      have good := ((run r u).2 j (Nat.le_trans (first.2 i yes) le) first).2
      exact ((world h xy ..).mp good |>.resolve_right (fun p => incompatible up p.2)).1
    · intro r yes u
      obtain ⟨j,early,hit,_⟩ := needed r yes u
      exact ⟨j,early,hit⟩

/-- One slot takes one tick. Dropping a response does not save time. -/
def poll (s : State) (k : Nat) (w : List Notice) (j : Nat) (C : Team Nat) :=
  Window.lifted s k (w.take j) C

def byTime (s : State) (k : Nat) (w : List Notice) (d : Nat) (C : Team Nat) :=
  ∃ j, j ≤ d ∧ poll s k w j C

theorem grows (s : State) (k : Nat) (w : List Notice) (d : Nat) :
    Increasing (byTime s k w d) := by
  rintro A B sub ⟨j,le,hit⟩
  exact ⟨j,le,Window.increasing s k _ sub hit⟩

end JointDecision.OneWindow
