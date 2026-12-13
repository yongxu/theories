import ReturnReopen

/-!
One transfer, three dates, two meanings of success.

The gift leaves the donor and enters the receiver at the end of tick 5.
The right cell is either always short, or stays long from tick 7, 8 or 9.
A report is a carrier displaced *from the right*, not a reading of occupancy.
-/
namespace ReturnDeadline

open ReturnPass Piece Cell ReturnMeeting ReturnReopen
open ReturnPressure (send pressure)

variable {M : Type} (rule : M → Visit → M × Bool)

def safe (z : M × State) :=
  ∀ n, (Nat.repeat (advance rule false) n z).2.stock ≠ []

def silent (z : M × State) :=
  ∀ n, let s := (Nat.repeat (advance rule true) n z).2
       s.right = true → (see s).back = none

private theorem shift {X : Type} (f : X → X) (z : X) (n : Nat) :
    Nat.repeat f (n+1) z = Nat.repeat f n (f z) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

private theorem stepSafe {z : M × State} (ok : safe rule z) :
    safe rule (advance rule false z) := by
  intro n
  rw [← shift]
  exact ok (n+1)

private theorem stepSilent {z : M × State} (h : silent rule z) :
    silent rule (advance rule true z) := by
  intro n
  rw [← shift]
  exact h (n+1)

/-- Just after sending to a still short right cell, the next dispatch
is left. At that dispatch the old right carrier expires unseen.
At the gate and after this step the one-spare theorem applies exactly. -/
private theorem spentOne (m : M) (u v x y : Piece)
    (ok : safe rule (m,⟨[u,x],false,last v,last y⟩)) :
    silent rule (m,⟨[u,x],false,last v,last y⟩) := by
  let z : M × State := (m,⟨[u,x],false,last v,last y⟩)
  let p := (m,supply u v [x])
  have step (w : Bool) : advance rule w z = advance rule w p := rfl
  have same (w : Bool) (n : Nat) :
      Nat.repeat (advance rule w) (n+1) z = Nat.repeat (advance rule w) (n+1) p := by
    rw [shift,shift,step]
  have enough : safe rule p := by
    intro n
    cases n with
    | zero => exact fun h => nomatch h
    | succ n => rw [← same]; exact ok (n+1)
  intro n
  change (Nat.repeat (advance rule true) n z).2.right = true → _
  cases n with
  | zero => exact fun h => Bool.noConfusion h
  | succ n =>
    change (Nat.repeat (advance rule true) (n+1) z).2.right = true →
      (see (Nat.repeat (advance rule true) (n+1) z).2).back = none
    rw [same]
    exact (noSafeReport rule m u v [x] (.inr ⟨x,rfl⟩) enough (n+1)).2.2

def report (s : State) := s.right && (see s).back.isSome

def fourVisits (z : M × State) :=
  let y := advance rule true z
  let x := advance rule true y
  report z.2 || report y.2 || report x.2 || report (advance rule true x).2

/-- Sending left with the right cell empty gives no right report
either at this dispatch or the next. -/
private theorem noPair (m : M) (u v x y : Piece) :
    let z := (m,supply u v [x,y])
    let t := advance rule true z
    (report z.2 || report t.2) = false := by
  change (false || report (send true (rule m (see (supply u v [x,y]))).2
      (supply u v [x,y]))) = false
  cases (rule m (see (supply u v [x,y]))).2 <;> rfl

/-- Skip both opportunities on ticks 7 and 8. Even sending right
at the first chance after that cannot return a carrier by tick 10. -/
private theorem skipped (m : M) :
    let y := (m,supply c b [a,c])
    let z := advance rule true y
    (report z.2 || report (advance rule true z).2) = false := by
  let y := (m,supply c b [a,c])
  let nxt := rule m (see y.2)
  have eq : advance rule true y = (nxt.1,⟨[a,c,b],nxt.2,spare c,empty⟩) := by
    change (nxt.1,send true nxt.2 y.2) = _
    cases nxt.2 <;> rfl
  change (report (advance rule true y).2 ||
    report (advance rule true (advance rule true y)).2) = false
  rw [eq]
  cases nxt.2 with
  | false => exact noPair rule nxt.1 a c c b
  | true =>
    let s : State := ⟨[a,c,b],true,spare c,empty⟩
    change (false || report (send true (rule nxt.1 (see s)).2 s)) = false
    cases (rule nxt.1 (see s)).2 <;> rfl

/-- z is the state just before tick 7. Any strategy that gets a
right return by tick 10 under early recovery, while keeping the
always-short queue alive, will *never* get one under tick-9 recovery. -/
private theorem twoDates (m : M) (q : Bool)
    (ok : safe rule (m,⟨[b,c,a],q,spare c,empty⟩))
    (fast : fourVisits rule (m,⟨[b,c,a],q,spare c,empty⟩) = true) :
    silent rule (advance rule false (advance rule false
      (m,⟨[b,c,a],q,spare c,empty⟩))) := by
  cases q with
  | true =>
    let z : M × State := (m,⟨[b,c,a],true,spare c,empty⟩)
    let next := rule m (see z.2)
    have first : advance rule false z = (next.1,⟨[c,a],false,last c,last b⟩) := by
      change (next.1,send false next.2 z.2) = _
      cases next.2 <;> rfl
    change silent rule (advance rule false (advance rule false z))
    rw [first]
    have h : safe rule (advance rule false z) := stepSafe rule ok
    rw [first] at h
    apply stepSilent rule
    exact spentOne rule next.1 c c a b h
  | false =>
    let z := (m,supply b c [c,a])
    let next := rule m (see z.2)
    have first (w : Bool) :
        advance rule w z = (next.1,⟨[c,a,c],next.2,spare b,empty⟩) := by
      change (next.1,send w next.2 z.2) = _
      cases next.2 <;> rfl
    cases e : next.2 with
    | false =>
      change fourVisits rule z = true at fast
      unfold fourVisits at fast
      rw [first,e] at fast
      have h := skipped rule next.1
      exact Bool.noConfusion (h.symm.trans fast)
    | true =>
      let z8 : M × State := (next.1,⟨[c,a,c],true,spare b,empty⟩)
      let after := rule next.1 (see z8.2)
      have second : advance rule false z8 = (after.1,⟨[a,c],false,last b,last c⟩) := by
        change (after.1,send false after.2 z8.2) = _
        cases after.2 <;> rfl
      have h : safe rule (advance rule false (advance rule false z)) :=
        stepSafe rule (stepSafe rule ok)
      change silent rule (advance rule false (advance rule false z))
      rw [first,e] at h ⊢
      rw [second] at h ⊢
      exact spentOne rule after.1 a b c c h

/-- This starts from the actual gift at tick 5. The same memory and
rule are used in the short, tick-7 and tick-9 worlds. The donor
remains intact throughout, independently of the recipient's choices. -/
theorem earlyOrLate (d e f h : Piece) (m : M) :
    let pair := transfer d [e,f] h
    let z := (m,pair.2)
    let t := advance rule false z
    (∀ n, intact true (onward pair.1 n) = true) ∧
    (safe rule z → fourVisits rule t = true →
      silent rule (advance rule false (advance rule false t))) := by
  refine ⟨fun n => (bothAgain d e f h n).2.1,?_⟩
  intro ok fast
  let p := transfer d [e,f] h
  let z := (m,p.2)
  let next := rule m (see (supply c a [b,c]))
  have first : advance rule false z = (next.1,⟨[b,c,a],next.2,spare c,empty⟩) := by
    change advance rule false (m,(transfer d [e,f] h).2) = _
    rw [(bothAgain d e f h 0).1]
    change (next.1,send false next.2 (supply c a [b,c])) = _
    cases next.2 <;> rfl
  have s : safe rule (advance rule false z) := stepSafe rule ok
  change fourVisits rule (advance rule false z) = true at fast
  change silent rule (advance rule false (advance rule false (advance rule false z)))
  rw [first] at s fast ⊢
  exact twoDates rule next.1 next.2 s fast

/-- No time of recovery is disclosed. At tick 6 keep the return
on the vane. Use the local contact rule on ticks 7 through 10.
Waiting a second tick before starting gives the alternative below. -/
theorem chooseStart (d e f h : Piece) (w : Bool) :
    let s := send false false (transfer d [e,f] h).2
    s = supply b c [c,a] ∧ send w false s = supply c b [a,c] := by
  rw [(bothAgain d e f h 0).1]
  exact ⟨rfl,rfl⟩

/-- The first dispatch of a trial is left, so an earlier recovery
makes no difference. The first right delivery is the following tick. -/
theorem firstRight (u v x y : Piece) (w w' : Bool) :
    let z := localStep w (supply u v [x,y])
    intact false z = true ∧ localStep w' z = seventh u v x y w' := by
  exact ⟨rfl,rfl⟩

private theorem alternate (r : Bool) (i j k : Piece) (q : List Piece) (n : Nat) :
    intact true (run true .bypass {alternating r i j k with stock := i :: q} n) = true := by
  have path (m : Nat) : ∃ p x y z rest,
      run true .bypass {alternating r i j k with stock := i :: q} m =
        {alternating p x y z with stock := x :: rest} := by
    induction m with
    | zero => exact ⟨r,i,j,k,q,rfl⟩
    | succ m ih =>
      obtain ⟨p,x,y,z,rest,h⟩ := ih
      change ∃ _ _ _ _ _, tick true .bypass (run true .bypass _ m) = _
      rw [h]
      cases rest with
      | nil => exact ⟨!p,y,z,x,[],by cases p <;> rfl⟩
      | cons u t => exact ⟨!p,u,z,x,t ++ [y],by cases p <;> rfl⟩
  obtain ⟨p,_,_,_,rest,h⟩ := path n
  rw [h]
  cases p <;> rfl

private theorem leftOnly (i j : Piece) (n : Nat) :
    intact false (run false .normal (loop i j) n) = true := by
  rcases persists false i j n with h | h <;> rw [h] <;> rfl

/-- The right cell is long on ticks 8 and 9 according to e and l.
Thereafter its width is constant. Read the pressure only on tick 11,
keep that one answer and use the selected route from then on. -/
theorem oneRead (e l : Bool) (mono : e = true → l = true) (n : Nat) :
    let s8 := seventh b c c a e
    let s9 := localStep l s8
    let s10 := localStep l s9
    let bit := pressure s10
    let s11 := send l bit s10
    intact false s8 = true ∧ intact false s9 = true ∧ intact false s10 = true ∧
    report s9 = e ∧ bit = l ∧ report s11 = l ∧
    intact l (run l (if bit then .bypass else .normal) s11 n) = true := by
  have eq : seventh b c c a e =
      ⟨[a,c],false,last b,if e then spare c else last c⟩ :=
    (firstLanding b c c a e).2
  rw [eq]
  cases e <;> cases l
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,leftOnly a b n⟩
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,alternate true a c b [] n⟩
  · exact Bool.noConfusion (mono rfl)
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,alternate true c c b [a] n⟩

/-- Without a pressure read, waiting until tick 9 to send right
guarantees permanent occupation from tick 9 and return on tick 11
for all three recovery dates. In the always-short world the same
rule keeps the source and the left cell alive. -/
theorem waitOne (n : Nat) :
    let s := seventh c b a c true
    let t := seventh c b a c false
    let u := localStep false t
    let v := localStep false u
    let w := localStep false v
    intact true (onward s n) = true ∧
    (see (localStep true s)).right = true ∧ (see (localStep true s)).back = some a ∧
    intact false t = true ∧ intact false u = true ∧ intact false v = true ∧
    intact false w = true ∧ intact false (run false .normal (localStep false w) n) = true := by
  have long : seventh c b a c true = full false c b c a :=
    (firstLanding c b a c true).2
  have short := (firstLanding c b a c false).2
  rw [long,short]
  refine ⟨keep false c b c a n,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  exact leftOnly c c n


/-- Transfer the tail in order. The giver loses each entry received
by the other side. Below the transfers are of size three and one. -/
def moveLast (count : Nat) (s t : State) : State × State :=
  let k := s.stock.length - count
  ({s with stock := s.stock.take k},{t with stock := t.stock ++ s.stock.drop k})

private theorem gift (d e f h : Piece) :
    moveLast 3 (donor d [e,f] 5) (runFrom h false 5) =
      (alternating true f d e,supply c a [a,b,c]) := by
  have five : donor d [e,f] 5 = ⟨[f,a,b,c],true,spare e,last d⟩ := rfl
  rw [five,spent]
  rfl

theorem donorChoice (d e f h : Piece) (n : Nat) :
    let z := moveLast 3 (donor d [e,f] 5) (runFrom h false 5)
    z.2 = supply c a [a,b,c] ∧
    (onward z.1 2).leftCell = empty ∧
    intact true (run true .bypass z.1 n) = true := by
  rw [gift]
  exact ⟨rfl,rfl,alternate true f d e [] n⟩

/-- For any queue of length at least two, local contact produces
another alternating state with the same queue length. -/
private theorem plenty (r : Bool) (i j k y : Piece) (q : List Piece) (n : Nat) :
    intact true (onward {alternating r i j k with stock := i :: y :: q} n) = true := by
  have path (m : Nat) : ∃ p x u v z rest,
      onward {alternating r i j k with stock := i :: y :: q} m =
        {alternating p x u v with stock := x :: z :: rest} := by
    induction m with
    | zero => exact ⟨r,i,j,k,y,q,rfl⟩
    | succ m ih =>
      obtain ⟨p,x,u,v,z,rest,h⟩ := ih
      change ∃ _ _ _ _ _ _, localStep true (onward _ m) = _
      rw [h]
      cases rest with
      | nil => exact ⟨!p,z,v,x,u,[],by cases p <;> rfl⟩
      | cons g t => exact ⟨!p,z,v,x,g,t ++ [u],by cases p <;> rfl⟩
  obtain ⟨p,_,_,_,_,_,h⟩ := path n
  rw [h]
  cases p <;> rfl

private theorem shortTail (n : Nat) :
    intact false (Nat.repeat (localStep false) n
      ⟨[a,c],true,spare c,empty⟩) = true := by
  have fixed (m : Nat) : Nat.repeat (localStep false) m (loop c c) = loop c c := by
    induction m with
    | zero => rfl
    | succ m ih => exact congrArg (localStep false) ih
  match n with
  | 0 | 1 => rfl
  | n+2 =>
    rw [shift,shift]
    change intact false (Nat.repeat (localStep false) n (loop c c)) = true
    rw [fixed]
    rfl

def eleven (w e l : Bool) (s : State) :=
  let s8 := localStep e (localStep w (send false false s))
  localStep l (localStep l (localStep l s8))

/-- Keep the return on the vane at tick 6, then use only the
original local rule. This time no pressure read is needed. -/
theorem extraCarrier (w e l : Bool) (mono : e = true → l = true) (n : Nat) :
    let s6 := send false false (supply c a [a,b,c])
    let s7 := localStep w s6
    let s8 := localStep e s7
    let s9 := localStep l s8
    let s10 := localStep l s9
    let s11 := eleven w e l (supply c a [a,b,c])
    intact false s6 = true ∧ intact false s7 = true ∧ intact false s8 = true ∧
    intact false s9 = true ∧ intact false s10 = true ∧
    report s9 = e ∧ report s11 = l ∧
    intact l (Nat.repeat (localStep l) n s11) = true := by
  have reached : localStep e (localStep w (send false false (supply c a [a,b,c]))) =
      ⟨[c,a,c],false,last a,if e then spare b else last b⟩ := rfl
  refine ⟨rfl,rfl,?_⟩
  dsimp only [eleven]
  rw [reached]
  cases e <;> cases l
  · exact ⟨rfl,rfl,rfl,rfl,rfl,shortTail n⟩
  · exact ⟨rfl,rfl,rfl,rfl,rfl,plenty true a a c c [] n⟩
  · exact Bool.noConfusion (mono rfl)
  · exact ⟨rfl,rfl,rfl,rfl,rfl,plenty true a a c b [c] n⟩

/-- The same donor steps, now evaluated at the proposed repayment date. -/
private theorem seventhStep (d e f : Piece) :
    run true .bypass (alternating true f d e) 7 = alternating false d e f := by
  change tick true .bypass (tick true .bypass (tick true .bypass
    (tick true .bypass (tick true .bypass (tick true .bypass
      (tick true .bypass (alternating true f d e))))))) = _
  rw [turns,turns,turns,turns,turns,turns,turns]
  rfl

private theorem emptyRight (n : Nat) :
    intact false (run false .normal ⟨[c],false,last c,last a⟩ n) = true := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold run
    rw [shift]
    exact leftOnly c c n

/-- At tick 12 return only the carrier that actually came back from
the right. Do not pay out of the last stock if there was no return.
The original donor continues to bypass. The recipient may now change
its own path, using only the event at the junction. -/
theorem offerBack (d e f h : Piece) (w early late : Bool)
    (mono : early = true → late = true) (n : Nat) :
    let z := moveLast 3 (donor d [e,f] 5) (runFrom h false 5)
    let s := eleven w early late z.2
    let owner := run true .bypass z.1 7
    let receiver := localStep late s
    let paid := moveLast 1 receiver owner
    let final := if report s then paid else (receiver,owner)
    owner.stock = [d] ∧ (see s).back = (if late then some a else none) ∧
    report s = late ∧ final.2.stock = (if late then [d,a] else [d]) ∧
    intact true (run true .bypass final.2 n) = true ∧
    intact late (run late (if report s then .bypass else .normal) final.1 n) = true ∧
    (late = false → paid.1.stock = []) ∧
    (early = false → late = true → (onward paid.1 2).rightCell = empty) := by
  rw [gift]
  have reached : localStep early (localStep w (send false false (supply c a [a,b,c]))) =
      ⟨[c,a,c],false,last a,if early then spare b else last b⟩ := rfl
  dsimp only [eleven]
  rw [seventhStep,reached]
  cases early <;> cases late
  · exact ⟨rfl,rfl,rfl,rfl,alternate false d e f [] n,emptyRight n,fun _ => rfl,
      fun _ bad => Bool.noConfusion bad⟩
  · exact ⟨rfl,rfl,rfl,rfl,alternate false d e f [a] n,alternate false c c a [] n,
      fun bad => Bool.noConfusion bad,fun _ _ => rfl⟩
  · exact Bool.noConfusion (mono rfl)
  · exact ⟨rfl,rfl,rfl,rfl,alternate false d e f [a] n,alternate false b c a [c] n,
      fun bad => Bool.noConfusion bad,fun bad => Bool.noConfusion bad⟩

/-- Keep the tick-7 recovery. Change only the return on tick 6:
use contact immediately. Thus the tick-12 return comes from the
left. Even its colour and the resulting queue agree with the
previous right return. A transfer is still physically affordable. -/
def shifted (s : State) := Nat.repeat (localStep true) 5 (localStep false s)

theorem otherSide (d e f h : Piece) (n : Nat) :
    let z := moveLast 3 (donor d [e,f] 5) (runFrom h false 5)
    let x := eleven true true true z.2
    let y := shifted z.2
    let s := localStep true x
    let t := localStep true y
    let owner := run true .bypass z.1 7
    let paid := moveLast 1 t owner
    report (Nat.repeat (localStep true) 2 (localStep false z.2)) = true ∧
    report x = true ∧ report y = false ∧
    (see x).back = some a ∧ (see y).back = some a ∧
    s.stock = [b,c,a] ∧ t.stock = s.stock ∧
    intact true s = true ∧ intact true t = true ∧
    intact true (onward paid.1 n) = true ∧
    intact true (run true .bypass paid.2 n) = true := by
  rw [gift]
  let start := supply c a [a,b,c]
  have eight : Nat.repeat (localStep true) 2 (localStep false start) =
      ⟨[c,a,c],true,spare b,last a⟩ := rfl
  have y11 : shifted start = ⟨[a,b,c],false,last a,spare c⟩ := by
    change localStep true (localStep true (localStep true
      (Nat.repeat (localStep true) 2 (localStep false start)))) = _
    rw [eight]
    rfl
  have x11 : eleven true true true start = ⟨[a,b,c],true,spare c,last a⟩ := by
    have reached : localStep true (localStep true (send false false start)) =
        ⟨[c,a,c],false,last a,spare b⟩ := rfl
    unfold eleven
    rw [reached]
    rfl
  dsimp only
  rw [seventhStep,eight,y11,x11]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,keep true b c c a n,
    alternate false d e f [a] n⟩

#print axioms earlyOrLate
#print axioms chooseStart
#print axioms firstRight
#print axioms oneRead
#print axioms waitOne
#print axioms donorChoice
#print axioms extraCarrier
#print axioms offerBack
#print axioms otherSide
end ReturnDeadline
