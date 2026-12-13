import AfterDemand

/-!
# One current bit cannot in general be replaced by a public history

The first movement must be selected before the second tick. If
something must be paid, at least one light must be available under
the two-site opening. If nothing may be spent, the next reader must
get the old answer from the line itself. Even these necessary conditions
force different first steps. The examples share the whole prior field
history, positions, payments and bypass decisions of the two customers
who supply the movement bit.
-/
namespace ReturnFuel.Rebuild.Fault.Front.Touch.Walking

open Dao.Core.LocalRegeneration
open Crew

/-- Necessary conditions in the encounter-present world alone. The
second movement is left free, even if it uses later information. -/
def Possible (s : State) (d : Int) (work : Bool) (first : Move 1) :=
  let j := 10+d+first.val
  if work then (idle s j || idle s (j+1)) = true else
    ∃ last : Move 1, register (idle (idle s)) (j+last.val) = true

theorem mustSignal {s : State} {d : Int} (q : Holds true s d)
    {work : Bool} {a : Move 1} (p : Possible s d work a) :
    (a.val = 1 ↔ work = false) := by
  have f := q.forward
  obtain ⟨l,r⟩ := a.property
  cases work
  · obtain ⟨b,ok⟩ := p
    obtain ⟨v,u⟩ := b.property
    suffices eq : a.val = 1 from by simp [eq]
    by_cases yes : a.val = 1
    · exact yes
    have lit := q.open.follow.lit (10+d+a.val+b.val) (by omega) (by omega)
    rw [register,lit] at ok
    contradiction
  · refine ⟨fun e => ?_,fun bad => by contradiction⟩
    have t (i : Int) (m : 10+d < i) : idle s i = false := by
      have cap := q.open.offered.2 rfl (i-d) (by omega)
      rwa [localAt,show i-d+d = i by omega] at cap
    change (idle s (10+d+a.val) || idle s (10+d+a.val+1)) = true at p
    rw [t _ (by omega),t _ (by omega)] at p
    contradiction

def steer (work : Bool) : Move 1 :=
  if work then ⟨-1,by decide⟩ else ⟨1,by decide⟩

theorem enoughSignal {s : State} {d : Int} (q : Holds true s d) (work : Bool) :
    Possible s d work (steer work) := by
  cases work
  · refine ⟨⟨1,by decide⟩,?_⟩
    change register (idle (idle s)) (10+d+1+1) = true
    rw [show 10+d+1+1 = 10+(d+2) by omega]
    exact q.open.follow.read
  · change (idle s (10+d+ -1) || idle s (10+d+ -1+1)) = true
    rw [show 10+d+ -1 = 9+d by omega,q.open.both.1]; rfl

def face (p : Flows) (h : Bool) (i : Nat) :=
  ((journey p h i).group.field,(journey p h i).d)

def scene (p : Flows) (h : Bool) (i : Nat) :=
  let v := journey p h i
  let z := stop p h i
  (want v.group.due,askClient v.group.client,z.place,z.group.field,z.a,z.b,z.rest)

theorem controls (p : Flows) (h : Bool) (n : Nat) :
    (want (journey p h n).group.due,askClient (journey p h n).group.client) = orders p n := by
  rw [(linked p h n).due,(linked p h n).third,orders,duePredicts,clientPredicts]

def SamePast (p q : Flows) (n : Nat) :=
  ∀ h, (∀ i, i ≤ n → face p h i = face q h i) ∧ (∀ i, i < n → scene p h i = scene q h i)

private theorem rewind (p q : Flows) (h : Bool) (i : Nat)
    (now : face p h i = face q h i) (d : orders p i = orders q i) :
    scene p h i = scene q h i ∧ face p h (i+1) = face q h (i+1) := by
  have f := congrArg Prod.fst now
  have x := congrArg Prod.snd now
  dsimp only [face] at f x
  have e : urgent p i = urgent q i := by rw [urgent,urgent,d]
  have a : (stop p h i).a = (stop q h i).a := by rw [(served _ _ _).a,d,(served _ _ _).a]
  have b : (stop p h i).b = (stop q h i).b := by rw [(served _ _ _).b,d,(served _ _ _).b]
  have y : (stop p h i).group.field = (stop q h i).group.field := congrArg idle f
  have z : (stop p h i).d = (stop q h i).d := x
  have r : (stop p h i).rest = (stop q h i).rest := by rw [Half.rest,Half.rest,y,z,a,b]
  constructor
  · have t := (controls p h i).trans (d.trans (controls q h i).symm)
    have u := congrArg Prod.fst t
    have v := congrArg Prod.snd t
    dsimp only at u v
    dsimp only [scene,Half.place]
    rw [u,v,signal,signal,e,z,y,a,b,r]
  · have step (p : Flows) :
        (journey p h (i+1)).group.field = idle (stop p h i).rest := rfl
    rw [face,face,step,step,r,moveBy,moveBy,x,e]

theorem common {p q : Flows} {n : Nat} (s : ∀ i, i < n → orders p i = orders q i) :
    SamePast p q n := by
  intro h
  have f (i : Nat) (l : i ≤ n) : face p h i = face q h i := by
    induction i with
    | zero => rfl
    | succ i ih => exact (rewind p q h i (ih (by omega)) (s i l)).2
  exact ⟨f,fun i l => (rewind _ _ _ _ (f i (by omega)) (s i l)).1⟩

def steady : Flows := ⟨⟨.a,.b,.c,fun _ => true,fun _ => true⟩,fun _ => true⟩
def failFirst : Flows := { steady with widths := fun i => decide (i ≠ 3) }
def failThird : Flows := { steady with clientWidth := fun i => decide (i ≠ 5) }

theorem firstFork :
    SamePast steady failFirst 2 ∧ orders steady 2 = (false,false) ∧
      orders failFirst 2 = (true,false) := by
  refine ⟨common ?_,rfl,rfl⟩
  intro i l
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl

theorem thirdFork :
    SamePast steady failThird 4 ∧ orders steady 4 = (false,false) ∧
      orders failThird 4 = (false,true) := by
  refine ⟨common ?_,rfl,rfl⟩
  intro i l
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl <;> rfl

open Dao.Core.Observation.Response

/-- Test only the first movement, on reached handoffs in the encounter-present
world. Serving both actual devices at the second tick is proved in WalkingRun. -/
def firstOK (x : Flows × Nat) (a : Move 1) :=
  let v := journey x.1 true x.2
  Possible v.group.field v.d (urgent x.1 x.2) a

/-- An arbitrary record suffices exactly when it can recover the current need.
This does not require knowing which device will draw. -/
theorem firstIff {M : Type} (read : Flows × Nat → M) :
    Shared (fun _ => True) read firstOK ↔
      ∃ d : M → Bool, ∀ x : Flows × Nat, d (read x) = urgent x.1 x.2 := by
  refine (sharedIffDecode (fun _ => True) read firstOK (fun x => urgent x.1 x.2)
    (fun a => decide (a.val ≠ 1)) steer ?_
    (fun x _ => enoughSignal (linked x.1 true x.2).holds _)).trans (by simp only [true_implies])
  intro x _ a ok
  have h := mustSignal (linked x.1 true x.2).holds ok
  change decide (a.val ≠ 1) = urgent x.1 x.2
  cases e : urgent x.1 x.2 with
  | false => exact decide_eq_false fun ne => ne (h.mpr e)
  | true => exact decide_eq_true fun eq => Bool.noConfusion (e.symm.trans (h.mp eq))

/-- At the same reached handoffs, replace the bit in the actual controller.
With the original second-tick allocation, a suitable decoder serves both
users in both histories. `Served.link` then supplies the next handoff.
This is existence of a controller, not success of every possible move. -/
theorem handoffIff {M : Type} (read : Flows × Nat → M) :
    Shared (fun _ => True) read firstOK ↔
      ∃ d : M → Bool, ∀ p n h,
        Served p h n { stop p h n with on := d (read (p,n)) } := by
  refine (firstIff read).trans ?_
  constructor
  · rintro ⟨d,hd⟩
    refine ⟨d,fun p n h => ?_⟩
    have bit : d (read (p,n)) = (stop p h n).on :=
      (hd (p,n)).trans (signal p h n).symm
    rw [bit]
    exact served p h n
  · rintro ⟨d,hd⟩
    refine ⟨d,fun x => ?_⟩
    have paid := hd x.1 x.2 true
    have bit := paid.need
    rw [paid.a,paid.b] at bit
    exact bit

/-- The signal is computed by the two devices before the head moves. -/
theorem localSignal (h : Bool) :
    Shared (fun _ => True) (fun x => (stop x.1 h x.2).on) firstOK := by
  apply (handoffIff _).mpr
  refine ⟨id,fun p n k => ?_⟩
  change Served p k n { stop p k n with on := (stop p h n).on }
  rw [signal p h n, ← signal p k n]
  exact served p k n

def Responds (policy : Flows → Nat → Move 1) (p : Flows) (n : Nat) :=
  firstOK (p,n) (policy p n)

/-- Even if every other choice is unrestricted, success at these
reached handoffs requires a distinction from each of the two users. -/
theorem distinguish (policy : Flows → Nat → Move 1)
    (ok : ∀ p n, Responds policy p n) :
    policy steady 2 ≠ policy failFirst 2 ∧ policy steady 4 ≠ policy failThird 4 := by
  obtain ⟨d,decodes⟩ := (firstIff (fun x => policy x.1 x.2)).mp ⟨id,fun x _ => ok x.1 x.2⟩
  have need (p : Flows) (n : Nat) (l : urgent steady n = false) (r : urgent p n = true) :
      policy steady n ≠ policy p n := by
    intro eq
    have a : d (policy steady n) = false := (decodes (steady,n)).trans l
    have b : d (policy p n) = true := (decodes (p,n)).trans r
    exact Bool.noConfusion (a.symm.trans ((congrArg d eq).trans b))
  exact ⟨need _ _ rfl rfl,need _ _ rfl rfl⟩

/-- A record based only on the listed public history fails already at the first fork. -/
theorem pastInsufficient {M : Type} (read : Flows × Nat → M)
    (publicOnly : ∀ p q n, SamePast p q n → read (p,n) = read (q,n)) :
    ¬ Shared (fun _ => True) read firstOK := by
  rintro ⟨f,ok⟩
  have sep := distinguish (fun p n => f (read (p,n))) (fun p n => ok (p,n) trivial)
  exact sep.1 (congrArg f (publicOnly _ _ _ firstFork.1))

#print axioms firstIff
#print axioms handoffIff
#print axioms localSignal
#print axioms pastInsufficient
#print axioms mustSignal
#print axioms enoughSignal
#print axioms controls
#print axioms common
#print axioms firstFork
#print axioms thirdFork
#print axioms distinguish

end ReturnFuel.Rebuild.Fault.Front.Touch.Walking
