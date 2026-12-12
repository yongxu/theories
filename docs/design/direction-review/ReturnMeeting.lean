import ReturnPressure

/-!
# What can reach the return junction on the old routes?

No remote read. A carrier can only arrive there by being displaced.
First keep the original three carriers. Then pay for exactly one extra
carrier at the back of the initial queue. Tags are colours, not serial
numbers. A queue with repeated colours still has one entry per carrier.
-/

namespace ReturnMeeting

open ReturnPass Piece Cell
open ReturnPressure (send occupied)

def start (reserve : List Piece) : State := {seed with stock := [a,b,c] ++ reserve}
def entry (q : List Piece) (w : Bool) := send w false (send w false (start q))

/-- Give the junction even the tags, the pre-departure queue and the
direction. The last field is the actual return before it takes a route. -/
structure Visit where
  stock : List Piece
  right : Bool
  back : Option Piece

def see (s : State) : Visit :=
  ⟨s.stock,s.right,match s.stock with
    | [] => none
    | _ :: _ => held (if s.right then s.rightCell else s.leftCell)⟩

/-- Any two settings on the first two ticks give the same three visits.
The difference at the far end of b's trip has not travelled back. -/
theorem firstVisits (q : List Piece) (w x y : Bool) :
    let s := start q
    let t := send w x s
    let u := send w y t
    u = entry q w ∧
    [see s,see t,see u] =
      [⟨a::b::c::q,false,none⟩,⟨b::c::q,true,none⟩,⟨c::q,false,some a⟩] := by
  cases x <;> cases y <;> exact ⟨rfl,rfl⟩

/-- Record the places that can stay occupied at every tick end from
tick two. A short right cell always expires on tick three. -/
def intact (w : Bool) (s : State) :=
  !s.stock.isEmpty && occupied s.leftCell && (!w || occupied s.rightCell)

theorem shortExpires (q : List Piece) (x : Bool) :
    (send false x (entry q false)).rightCell = empty := by cases x <;> rfl

/-- With three carriers the first action is common, but we even grant
unrelated fourth actions, as if both settings were revealed by then. -/
theorem noThree (first short long : Bool) :
    (intact false (send false short (send false first (entry [] false))) &&
     intact true (send true long (send true first (entry [] true)))) = false := by
  cases first <;> cases short <;> cases long <;> rfl

/-- The first bypass creates the first possible difference in a visit.
In the short setting the remaining stock is just what is left after
taking one element from q ++ [a]. -/
theorem probe (q : List Piece) (w next : Bool) :
    let t := send w true (entry q w)
    see t = ⟨q ++ [a],true,if w then some b else none⟩ ∧
    (send w next t).stock = (if w then (q ++ [a]).tail ++ [b] else (q ++ [a]).tail) := by
  cases q <;> cases w <;> cases next <;> exact ⟨rfl,rfl⟩

/-- After the first ordinary return in the three-carrier case, either
the same two pieces continue to exchange, or the last carrier heads to
an empty right cell. No subsequent visit can retrieve that carrier. -/
private inductive Twins : State → State → Prop where
  | exchange (u v : Piece) (z : Option Piece) :
      Twins (loop u v) ⟨[u],false,spare v,thin z⟩
  | lastTrip (u v : Piece) :
      Twins ⟨[u],true,spare v,empty⟩ ⟨[u],true,spare v,empty⟩
  | silent (r : Bool) (l x y : Cell) :
      Twins ⟨[],r,l,x⟩ ⟨[],r,l,y⟩

private theorem together {s t : State} (h : Twins s t) :
    see s = see t ∧ ∀ x, Twins (send false x s) (send true x t) := by
  cases h with
  | exchange u v z =>
    refine ⟨rfl,?_⟩
    intro x
    cases x
    · cases z <;> exact .exchange v u none
    · cases z <;> exact .lastTrip v u
  | lastTrip u v =>
    refine ⟨rfl,?_⟩
    intro x
    cases x <;> exact .silent false (last v) (last u) (spare u)
  | silent r l x y => exact ⟨rfl,fun _ => .silent r (idle l) (idle x) (idle y)⟩

/-- Memory can include the whole past and its own actions. -/
def advance {M : Type} (rule : M → Visit → M × Bool) (w : Bool) (z : M × State) :=
  let pair := rule z.1 (see z.2)
  (pair.1,send w pair.2 z.2)

def afterHit {M : Type} (rule : M → Visit → M × Bool) (m : M) (w : Bool) (n : Nat) :=
  Nat.repeat (advance rule w) n (m,send w false (entry [] w))

theorem neverAgain {M : Type} (rule : M → Visit → M × Bool) (m : M) (n : Nat) :
    let x := afterHit rule m false n
    let y := afterHit rule m true n
    x.1 = y.1 ∧ see x.2 = see y.2 := by
  have sync (k : Nat) :
      (afterHit rule m false k).1 = (afterHit rule m true k).1 ∧
      Twins (afterHit rule m false k).2 (afterHit rule m true k).2 := by
    induction k with
    | zero => exact ⟨rfl,.exchange a c (some b)⟩
    | succ k ih =>
      obtain ⟨same,h⟩ := ih
      have eq := together h
      change (advance rule false (afterHit rule m false k)).1 =
          (advance rule true (afterHit rule m true k)).1 ∧
        Twins (advance rule false (afterHit rule m false k)).2
          (advance rule true (afterHit rule m true k)).2
      dsimp only [advance]
      rw [same,eq.1]
      exact ⟨rfl,eq.2 _⟩
  exact ⟨(sync n).1,(together (sync n).2).1⟩

/-- The head has departed, the return has not joined the queue yet.
Only an actual return can encounter the next waiting carrier. -/
def meets (v : Visit) : Option Piece :=
  match v.back with
  | none => none
  | some _ =>
    match v.stock with
    | [] | [_] => none
    | _ :: p :: _ => some p

def localStep (w : Bool) (s : State) := send w (meets (see s)).isSome s

def runFrom (d : Piece) (w : Bool) (n : Nat) :=
  Nat.repeat (localStep w) n (start [d])

private theorem third (d : Piece) (w : Bool) :
    runFrom d w 3 = ⟨[d,a],true,spare c,if w then last b else empty⟩ := by
  cases w <;> rfl

private theorem fourth (d : Piece) (w : Bool) :
    runFrom d w 4 =
      ⟨if w then [a,b] else [a],false,last c,if w then spare d else last d⟩ := by
  change localStep w (runFrom d w 3) = _
  rw [third]
  cases w <;> rfl

theorem contacts (d : Piece) (w : Bool) :
    runFrom d w 2 = entry [d] w ∧
    meets (see (runFrom d w 2)) = some d ∧
    (see (runFrom d w 3)).back = (if w then some b else none) ∧
    (see (runFrom d w 4)).back = some c ∧
    meets (see (runFrom d w 4)) = (if w then some b else none) := by
  rw [third,fourth]
  cases w <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private def pair (r : Bool) (u d v z : Piece) : State :=
  {alternating r u v z with stock := [u,d]}

private inductive Ready : Bool → State → Prop where
  | both (r : Bool) (u d v z : Piece) : Ready true (pair r u d v z)
  | first (d : Piece) : Ready false (entry [d] false)
  | second (d : Piece) : Ready false ⟨[d,a],true,spare c,empty⟩
  | third (d : Piece) : Ready false ⟨[a],false,last c,last d⟩
  | exchange (u v : Piece) : Ready false (loop u v)

private theorem progress {w : Bool} {s : State} (h : Ready w s) :
    intact w s = true ∧ Ready w (localStep w s) := by
  cases h with
  | both r u d v z =>
    cases r
    · exact ⟨rfl,.both true d v z u⟩
    · exact ⟨rfl,.both false d v z u⟩
  | first d => exact ⟨rfl,.second d⟩
  | second d => exact ⟨rfl,.third d⟩
  | third d => exact ⟨rfl,.exchange c a⟩
  | exchange u v => exact ⟨rfl,.exchange v u⟩

theorem four (d : Piece) (w : Bool) (n : Nat) :
    intact w (runFrom d w (2+n)) = true := by
  have ok (k : Nat) : Ready w (runFrom d w (2+k)) := by
    induction k with
    | zero =>
      cases w
      · exact .first d
      · exact .both false c d a b
    | succ k ih => exact (progress ih).2
  exact (progress (ok n)).1

/-- The controller starts with the same memory in either setting. Its
only input is the visit at the junction, including an absent return. -/
def play {M : Type} (rule : M → Visit → M × Bool) (m : M)
    (q : List Piece) (w : Bool) (n : Nat) :=
  Nat.repeat (advance rule w) n (m,start q)

def Enough (q : List Piece) : Prop :=
  ∃ (M : Type) (rule : M → Visit → M × Bool) (m : M),
    ∀ w n, intact w (play rule m q w (2+n)).2 = true

private theorem openTwo {M : Type} (rule : M → Visit → M × Bool) (m : M) (w : Bool) :
    play rule m [] w 2 =
      ((rule (rule m ⟨[a,b,c],false,none⟩).1 ⟨[b,c],true,none⟩).1,entry [] w) := by
  have one (x : Bool) : send w x (start []) = ⟨[b,c],true,spare a,empty⟩ := by
    cases x <;> rfl
  have twoSteps (y : Bool) : send w y ⟨[b,c],true,spare a,empty⟩ = entry [] w := by
    cases y <;> rfl
  change advance rule w (advance rule w (m,start [])) = _
  dsimp only [advance]
  rw [one,twoSteps]
  rfl

/-- A sharp cost for this starting configuration and these actions.
No memory suffices with no reserve, one colour-blind contact suffices
with a single extra carrier of any colour. -/
theorem reserve (d : Piece) : (¬ Enough []) ∧ Enough [d] := by
  constructor
  · rintro ⟨M,rule,m,h⟩
    let lastTwo (w : Bool) (z : M × State) :=
      intact w (advance rule w (advance rule w z)).2
    have ok (w : Bool) : lastTwo w (play rule m [] w 2) = true := h w 2
    have both (u : M) :
        (lastTwo false (u,entry [] false) && lastTwo true (u,entry [] true)) = false :=
      noThree (rule u ⟨[c],false,some a⟩).2
        (rule (advance rule false (u,entry [] false)).1
          (see (advance rule false (u,entry [] false)).2)).2
        (rule (advance rule true (u,entry [] true)).1
          (see (advance rule true (u,entry [] true)).2)).2
    have bad := both (rule (rule m ⟨[a,b,c],false,none⟩).1 ⟨[b,c],true,none⟩).1
    rw [← openTwo,← openTwo,ok,ok] at bad
    exact Bool.noConfusion bad
  · let rule (_ : Unit) (v : Visit) := ((),(meets v).isSome)
    refine ⟨Unit,rule,(),?_⟩
    intro w n
    have same (k : Nat) : (play rule () [d] w k).2 = runFrom d w k := by
      induction k with
      | zero => rfl
      | succ k ih => exact congrArg (localStep w) ih
    rw [same]
    exact four d w n

/-- Independent choices on ticks 3 to 6, including adaptive ones once
realized. Checks all three tick ends at which a mistake could show. -/
def throughSix (d : Piece) (w x y z t : Bool) :=
  let fourth := send w y (send w x (entry [d] w))
  let fifth := send w z fourth
  let sixth := send w t fifth
  intact w fourth && intact w fifth && intact w sixth

theorem forced (d : Piece) (x y z t : Bool) :
    throughSix d true x y z t = (x && y && z) ∧
    throughSix d false true y z t = !z := by
  cases x <;> cases y <;> cases z <;> cases t <;> exact ⟨rfl,rfl⟩

/-- Flip only the route of the returning c. Its place in the queue is
unchanged, but the next delivery fails in a different place. -/
theorem partOnce (d : Piece) (w : Bool) :
    let s := runFrom d w 4
    let hit := send w (!w) s
    let ok := localStep w s
    hit.stock = ok.stock ∧ hit.leftCell = ok.leftCell ∧
    hit.rightCell = ok.rightCell ∧ hit.right ≠ ok.right ∧
    (if w then (localStep w hit).rightCell = empty else (localStep w hit).stock = []) := by
  rw [fourth]
  cases w <;> exact ⟨rfl,rfl,rfl,fun bad => Bool.noConfusion bad,rfl⟩

#print axioms firstVisits
#print axioms shortExpires
#print axioms noThree
#print axioms probe
#print axioms neverAgain
#print axioms contacts
#print axioms four
#print axioms reserve
#print axioms forced
#print axioms partOnce

end ReturnMeeting
