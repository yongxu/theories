import WalkingRun
import LastPayment

/-!
# The five original material histories

Index rotating users by identity again, at every tick. Show that all
actual withdrawals as well as all individual carrier states agree with
the corresponding single-user runs. This gives the archived account
without attributing a credit to any unexercised offer.
-/
namespace ReturnFuel.Rebuild.Fault.Front.Touch.Walking

open Crew
open ReturnPass (Piece)

abbrev Course := Nat → Device

def atTick (p : Flows) (h : Bool) (t : Nat) : Group :=
  if t%2 = 0 then (journey p h (t/2)).group else (stop p h (t/2)).group

def rotating (p : Flows) (h b : Bool) (t : Nat) : Device :=
  let g := atTick p h t
  if clock true (t/2) == b then g.due else g.next

def thirdUnit (p : Flows) (h : Bool) (t : Nat) := (atTick p h t).client.2

def debit (p : Flows) (h b : Bool) (t : Nat) := slot b t && (stop p h (t/2)).a

def thirdDebit (p : Flows) (h : Bool) (t : Nat) := decide (t%2 = 1) && (stop p h (t/2)).b

def firstTwo (u z : Piece) (h b : Bool) (t : Nat) : Device :=
  let m := machines u z false h t
  if b then m.a else m.b

def scheme (p : Flows) (b : Bool) := Relay.trial (tag p b) (slot b) Relay.free
def otherScheme (p : Flows) := Trials.localRun remember false p.third (clock false)

def Tracks (r : Course) (e : Stream) (t : Trials) (w : Stream) :=
  r = t.go w ∧ e = t.payment w

def live (r : Course) := Succeeds fun i => view (r i)

theorem follows (p : Flows) (h b : Bool) :
    Tracks (rotating p h b) (debit p h b) (scheme p b) (p.source b) := by
  have u (i : Nat) : unit p b i = (scheme p b).go (p.source b) i := Relay.plain ..
  constructor
  · funext i
    rw [← u,rotating,atTick]
    by_cases a : i%2 = 0
    · rw [if_pos a,(linked _ _ _).due,(linked _ _ _).next,show 2*(i/2) = i by omega]
      cases clock true (i/2) <;> cases b <;> rfl
    · rw [if_neg a,(served _ _ _).due,(served _ _ _).next,show 2*(i/2)+1 = i by omega]
      cases clock true (i/2) <;> cases b <;> rfl
  · funext i
    have a : (scheme p b).payment (p.source b) i = used (unit p b i) (slot b i) := by
      rw [u]; rfl
    rw [a,debit]
    cases e : slot b i with
    | false => rfl
    | true =>
      obtain ⟨odd,same⟩ := Bool.and_eq_true _ _ |>.mp e
      have r := of_decide_eq_true odd
      have q := eq_of_beq same
      rw [(served _ _ _).a,orders]
      dsimp only
      rw [q,show 2*(i/2)+1 = i by omega,Bool.true_and]

theorem thirdFollows (p : Flows) (h : Bool) :
    Tracks (thirdUnit p h) (thirdDebit p h) (otherScheme p) p.clientWidth := by
  constructor
  · funext i
    rw [thirdUnit,atTick]
    split
    · rw [(linked _ _ _).third,show 2*(i/2) = i by omega]; rfl
    · rw [(served _ _ _).third,show 2*(i/2)+1 = i by omega]; rfl
  · funext i
    change thirdDebit p h i = draws (clock false i) (model p.toInput i).2
    by_cases a : i%2 = 0
    · obtain ⟨n,rfl⟩ : ∃ n, i = 2*n := ⟨i/2,by omega⟩
      rw [thirdDebit,(odds n).1,decide_eq_false (by omega : ¬ (2*n)%2 = 1)]
      rfl
    obtain ⟨n,rfl⟩ : ∃ n, i = 2*n+1 := ⟨i/2,by omega⟩
    rw [thirdDebit,(odds n).2,show (2*n+1)/2 = n by omega,
      decide_eq_true (by omega : (2*n+1)%2 = 1),(served _ _ _).b]
    rfl

theorem incumbent (u z : Piece) (h b : Bool) :
    Tracks (firstTwo u z h b) (takes false)
      (Relay.trial (if b then u else z) (if b then supplyA false h else supplyB false h)
        Relay.free) width := by
  let d := if b then u else z
  let p := if b then supplyA false h else supplyB false h
  have result (i : Nat) : firstTwo u z h b i = Relay.automatic d p width i := by
    induction i with
    | zero =>
      rw [firstTwo,machines,reached,reached]
      cases b <;> rfl
    | succ i ih =>
      rw [Relay.automatic,← ih]
      dsimp only [firstTwo,machines,applyOrder]
      rw [(followsPath u z false h i).1]
      cases b <;> rfl
  have eq := fun i => (result i).trans (Relay.plain d p width i)
  refine ⟨funext eq,?_⟩
  funext i
  change takes false i = used ((Relay.trial d p Relay.free).go width i) (p i)
  rw [← eq]
  have paidAt := actualDraw u z false h i
  rw [bothPaid] at paidAt
  dsimp only at paidAt
  rw [(followsPath u z false h i).1] at paidAt
  cases b
  · exact (congrArg Prod.snd paidAt).symm
  · exact (congrArg Prod.fst paidAt).symm

def record (r : Course) (e : Stream) : Nat → List RenewalLedger.Event
  | 0 => []
  | n+1 => record r e n ++ ((if e n then Book.cycle else []) ++
    List.replicate (retired (r n).live).length RenewalLedger.Event.cWear)

def Checked (r : Course) (e : Stream) :=
  ∀ n, RenewalLedger.Trace (fun _ => True) (Book.level 2 2) (record r e n)
      (Book.book (view (r n))) ∧
    (view (r n)).active + (r n).worn.length = 4 ∧
    (view (r n)).active + total (fun i => (retired (r i).live).length) n =
      2 + total (fun i => (e i).toNat) n

theorem Tracks.book {r : Course} {e w : Stream} {t : Trials} (a : Tracks r e t w) :
    Checked r e := by
  obtain ⟨rfl,rfl⟩ := a
  intro n
  have eq : record (t.go w) (t.payment w) n = t.events w n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [record,ih,Trials.events,Book.events,Trials.state,spends,ages]
      rfl
  have l : (fun i => (retired (t.go w i).live).length) =
      (fun i => (t.state w i).wear) := funext fun i => (ages _).symm
  rw [eq,l]
  exact ⟨t.recorded w n,t.material w n,t.balance w n⟩

theorem books (p : Flows) (u z : Piece) (h : Bool) :
    (∀ b, Checked (firstTwo u z h b) (takes false)) ∧
    (∀ b, Checked (rotating p h b) (debit p h b)) ∧ Checked (thirdUnit p h) (thirdDebit p h) :=
  ⟨fun b => (incumbent u z h b).book,fun b => (follows p h b).book,(thirdFollows p h).book⟩

theorem five (p : Flows) (u z : Piece) (h : Bool) :
    (∀ b, live (firstTwo u z h b)) ∧
    (∀ b, Lasting (p.source b) → live (rotating p h b)) ∧
    (Lasting p.clientWidth → live (thirdUnit p h)) ∧
    ∀ n, register (journey p h n).group.field (10+(journey p h n).d) = h := by
  refine ⟨?_,?_,?_,answer p h⟩
  · intro b
    cases b
    · exact (bothLive u z false h).2
    · exact (bothLive u z false h).1
  · intro b a
    rw [(follows p h b).1]
    exact Relay.easy _ _ (turns b) _ a
  · intro a
    rw [(thirdFollows p h).1]
    exact enough _ (pulses false) _ a

#print axioms follows
#print axioms thirdFollows
#print axioms incumbent
#print axioms Tracks.book
#print axioms books
#print axioms five

end ReturnFuel.Rebuild.Fault.Front.Touch.Walking
