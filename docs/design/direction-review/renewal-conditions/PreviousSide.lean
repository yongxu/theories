import OpenAgain

/-!
# What has to be remembered if the outlet is dark at the handoff?

Compare all time-independent routes using just queue length, direction
and the presence of a return. No colour tags, pulse phase or worn stock
are available. A single additional bit reports the last departure side.
-/
namespace ReturnFuel

open ReturnPass (Piece)

abbrev Table := Nat → Bool → Bool → Bool

def fixed (a : Table) : Control Unit :=
  fun _ v => ((), a v.stock.length v.right v.back.isSome)

def plain (a : Table) (d : Piece) (b : Bool) (w : Stream) (n : Nat) : Frame :=
  view (play (fixed a) () d (clock b) w n).2

def tick (a : Table) (f : Frame) (p w : Bool) :=
  f.next p w (a f.q f.right f.returns)

theorem tableStep (a : Table) (d : Piece) (b : Bool) (w : Stream) (n : Nat) :
    plain a d b w (n+1) = tick a (plain a d b w n) (clock b n) (w n) := by
  simp only [plain, play, fixed, project, tick, reads]
  rfl

/-- On a permanently long right side, a safe rule that waits with one
and departs with two goes around a four-tick loop. If it waits with two
as well, either it never departs or it repeats a six-tick loop. -/
private inductive Stuck (a : Table) : Bool → Frame → Prop where
  | start : Stuck a false ⟨1,false,2,0,2⟩
  | later : Stuck a true ⟨1,false,2,0,2⟩
  | second : Stuck a false ⟨2,false,2,0,1⟩
  | soon (h : a 2 false true = true) : Stuck a true ⟨2,true,2,0,1⟩
  | noNext (h : a 2 false true = true) : Stuck a false ⟨1,false,1,2,1⟩
  | spent (h : a 2 false true = true) : Stuck a true ⟨1,false,2,1,1⟩
  | waits (h : a 2 false true = false) : Stuck a true ⟨2,false,2,0,1⟩
  | full (h : a 2 false true = false) : Stuck a false ⟨3,false,2,0,0⟩
  | held (h : a 2 false true = false) (k : a 3 false true = false) :
      Stuck a true ⟨3,false,2,0,0⟩
  | out (h : a 2 false true = false) : Stuck a true ⟨3,true,2,0,0⟩
  | slow (h : a 2 false true = false) : Stuck a false ⟨2,false,1,2,0⟩
  | loses (h : a 2 false true = false) : Stuck a true ⟨2,false,2,1,0⟩

private theorem trap {a : Table} {p : Bool} {f : Frame}
    (first : a 1 false true = false) (s : Stuck a p f) :
    Stuck a (!p) (tick a f p true) := by
  cases s with
  | start => unfold tick; change Stuck a true (Frame.next _ false true (a 1 false true))
             rw [first]; exact .later
  | later => unfold tick; change Stuck a false (Frame.next _ true true (a 1 false true))
             rw [first]; exact .second
  | second =>
    change Stuck a true (Frame.next _ false true (a 2 false true))
    cases h : a 2 false true
    · exact .waits h
    · exact .soon h
  | soon h => exact .noNext h
  | noNext h =>
    change Stuck a true (Frame.next _ false true (a 1 false true))
    rw [first]; exact .spent h
  | spent _ =>
    change Stuck a false (Frame.next _ true true (a 1 false true))
    rw [first]; exact .second
  | waits h =>
    change Stuck a false (Frame.next _ true true (a 2 false true))
    rw [h]; exact .full h
  | full h =>
    change Stuck a true (Frame.next _ false true (a 3 false true))
    cases k : a 3 false true
    · exact .held h k
    · exact .out h
  | held h k =>
    change Stuck a false (Frame.next _ true true (a 3 false true))
    rw [k]; exact .full h
  | out h => exact .slow h
  | slow h =>
    change Stuck a true (Frame.next _ false true (a 2 false true))
    rw [h]; exact .loses h
  | loses h =>
    change Stuck a false (Frame.next _ true true (a 2 false true))
    rw [h]; exact .second

def always : Stream := fun _ => true

theorem dark (a : Table) (d : Piece) :
    ¬ Succeeds (plain a d false always) := by
  intro ok
  cases first : a 1 false true
  · have stuck (n : Nat) : Stuck a (clock false n) (plain a d false always n) := by
      induction n with
      | zero => exact .start
      | succ n ih => rw [tableStep]; exact trap first ih
    have never {p f} (h : Stuck a p f) : f.evidence = false := by cases h <;> rfl
    obtain ⟨n,_,yes⟩ := ok.2.2 0
    rw [never (stuck n)] at yes
    exact Bool.noConfusion yes
  · have one : plain a d false always 1 = ⟨1,true,2,0,2⟩ := by
      rw [tableStep]
      change Frame.next ⟨1,false,2,0,2⟩ false true (a 1 false true) = _
      rw [first]; rfl
    have alive := (ok.1 2).1
    rw [tableStep,one] at alive
    exact Nat.not_lt_zero _ alive

theorem bitNeeded (d : Piece) :
    (¬ ∃ a : Table, Finds (fixed a) () d (clock false)) ∧
    Finds remember false d (clock false) := by
  refine ⟨?_,enough d (pulses false)⟩
  rintro ⟨a,f⟩
  exact dark a d (f always ⟨0,fun _ _ => rfl⟩)


def bypass : Table := fun _ _ _ => true

private inductive InStep : Bool → Frame → Prop where
  | start : InStep true ⟨1,false,2,0,2⟩
  | flying (w : Bool) : InStep false (right w).2
  | small (w : Bool) : InStep true (missed w).2
  | large (w : Bool) : InStep true (left w).2

private theorem keeps {p : Bool} {f : Frame} (s : InStep p f) (w : Bool) :
    InStep (!p) (tick bypass f p w) := by
  cases s with
  | start => exact .flying false
  | flying b => cases b; exact .small w; exact .large w
  | small b | large b =>
    cases b
    · exact .flying false
    · exact .flying true

private theorem continuing {p : Bool} {f : Frame} (s : InStep p f) :
    let z := tick bypass (tick bypass f p true) (!p) true
    0 < z.r ∧ (z.evidence = true ∨ (tick bypass z p true).evidence = true) := by
  cases s with
  | start => decide
  | flying b | small b | large b => cases b <;> decide

theorem bright (d : Piece) : Finds (fixed bypass) () d (clock true) := by
  intro w last
  obtain ⟨k,wide⟩ := last
  let f := plain bypass d true w
  change Succeeds f
  have ok (n : Nat) : InStep (clock true n) (f n) := by
    induction n with
    | zero => exact .start
    | succ n ih => unfold f; rw [tableStep]; exact keeps ih _
  have alive {p s} (h : InStep p s) : viable s := by
    cases h <;> exact ⟨Nat.succ_pos _,Nat.succ_pos _⟩
  have pair (n : Nat) (kn : k ≤ n) :
      0 < (f (n+2)).r ∧ ((f (n+2)).evidence = true ∨ (f (n+3)).evidence = true) := by
    unfold f
    rw [tableStep _ _ _ _ (n+2),tableStep _ _ _ _ (n+1),tableStep _ _ _ _ n,
      wide (n+2) (by omega),wide (n+1) (by omega),wide n kn]
    have two : clock true (n+2) = clock true n := Bool.not_not _
    rw [two]
    exact continuing (ok n)
  refine ⟨fun n => alive (ok n), ⟨k+2,?_⟩,?_⟩
  · intro n kn
    have h := (pair (n-2) (by omega)).1
    rwa [Nat.sub_add_cancel (by omega : 2 ≤ n)] at h
  · intro i
    rcases (pair (max k i) (Nat.le_max_left _ _)).2 with h|h
    · exact ⟨max k i + 2,by omega,h⟩
    · exact ⟨max k i + 3,by omega,h⟩

theorem phaseIff (d : Piece) (b : Bool) :
    (∃ a : Table, Finds (fixed a) () d (clock b)) ↔ b = true := by
  cases b
  · exact ⟨fun ok => False.elim ((bitNeeded d).1 ok),fun bad => Bool.noConfusion bad⟩
  · exact ⟨fun _ => rfl,fun _ => ⟨bypass,bright d⟩⟩


/-- A clock that knows the first phase changes the comparison. If the
first tick is dark, keep the original turn once. Then bypass forever.
This uses no information from the reports. -/
def timed : Control Bool := fun ready _ => (true,ready)

private theorem fromBright (d : Piece) (w : Stream) (n : Nat) :
    view (play timed false d (clock false) w (n+1)).2 =
    plain bypass d true (fun t => w (t+1)) n := by
  have shift (i : Nat) : clock false (i+1) = clock true i := by
    induction i with
    | zero => rfl
    | succ i ih => exact congrArg Bool.not ih
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tableStep]
    have ready : (play timed false d (clock false) w (n+1)).1 = true := rfl
    rw [play]
    simp only [timed,project]
    rw [ready,shift,ih]
    rfl

theorem waitOnce (d : Piece) : Finds timed false d (clock false) := by
  intro w last
  obtain ⟨k,h⟩ := last
  let after := plain bypass d true (fun t => w (t+1))
  have ok : Succeeds after := bright d _ ⟨k,fun n kn => h (n+1) (by omega)⟩
  obtain ⟨j,hj⟩ := ok.2.1
  refine ⟨?_,⟨j+1,?_⟩,?_⟩
  · intro n
    cases n with
    | zero => exact ⟨Nat.succ_pos _,Nat.succ_pos _⟩
    | succ n => dsimp only; rw [fromBright]; exact ok.1 _
  · intro n hn
    cases n with
    | zero => omega
    | succ n => dsimp only; rw [fromBright]; exact hj n (by omega)
  · intro i
    obtain ⟨n,hn,yes⟩ := ok.2.2 i
    refine ⟨n+1,by omega,?_⟩
    dsimp only; rw [fromBright]
    exact yes

#print axioms dark
#print axioms bitNeeded
#print axioms bright
#print axioms phaseIff
#print axioms waitOnce
end ReturnFuel
