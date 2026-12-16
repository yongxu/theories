import ReturnMeeting

/-!
# When can the right side matter again?

After the actual four-carrier failure, only the left exchange remains.
A change in lifetime affects new arrivals only. No remote observation.
A single transfer between queues is the only extra operation below.
-/

namespace ReturnReopen

open ReturnPass Piece Cell ReturnMeeting
open ReturnPressure (send)

def supply (u v : Piece) (q : List Piece) : State := {loop u v with stock := u :: q}

theorem spent (d : Piece) : runFrom d false 5 = loop c a := by
  have atFour : runFrom d false 4 = ⟨[a],false,last c,last d⟩ := rfl
  change localStep false (runFrom d false 4) = _
  rw [atFour]
  rfl

/-- The local rule never goes back, at any sequence of widths.
Overriding one return sends the last carrier into an empty cell. -/
theorem closed (u v : Piece) (w w' next : Bool) :
    localStep w (loop u v) = loop v u ∧
    see (send w true (loop u v)) = ⟨[v],true,none⟩ ∧
    (send w' next (send w true (loop u v))).stock = [] := by
  cases next <;> exact ⟨rfl,rfl,rfl⟩

/-- Paired states from which a local controller that keeps the short
queue going still cannot tell whether the right cell has lengthened. -/
private inductive Hidden : State → State → Prop where
  | single (u v : Piece) (z : Option Piece) :
      Hidden (loop u v) ⟨[u],false,spare v,thin z⟩
  | double (u v x : Piece) :
      Hidden (supply u v [x]) (supply u v [x])
  | out (x v u : Piece) :
      Hidden ⟨[x,v],true,spare u,empty⟩ ⟨[x,v],true,spare u,empty⟩
  | waiting (v u x : Piece) :
      Hidden ⟨[v],false,last u,last x⟩ ⟨[v],false,last u,spare x⟩

private theorem lock {s t : State} (h : Hidden s t) :
    see s = see t ∧ ∀ p q, (send false q (send false p s)).stock ≠ [] →
      Hidden (send false p s) (send true p t) := by
  cases h with
  | single u v z =>
    refine ⟨rfl,?_⟩
    intro p q ok
    cases p
    · cases z <;> exact .single v u none
    · exact False.elim (ok (closed u v false false q).2.2)
  | double u v x =>
    refine ⟨rfl,?_⟩
    intro p _ _
    cases p
    · exact .double x u v
    · exact .out x v u
  | out x v u =>
    refine ⟨rfl,?_⟩
    intro p _ _
    cases p <;> exact .waiting v u x
  | waiting v u x =>
    refine ⟨rfl,?_⟩
    intro p q ok
    cases p
    · exact .single u v (some x)
    · cases q <;> exact False.elim (ok rfl)

def trial {M : Type} (rule : M → Visit → M × Bool) (m : M) (s : State)
    (w : Bool) (n : Nat) := Nat.repeat (advance rule w) n (m,s)

private theorem blind {M : Type} (rule : M → Visit → M × Bool) (m : M)
    (s : Bool → State) (initial : Hidden (s false) (s true))
    (safe : ∀ n, (trial rule m (s false) false n).2.stock ≠ []) (n : Nat) :
    let a := trial rule m (s false) false n
    let b := trial rule m (s true) true n
    a.1 = b.1 ∧ see a.2 = see b.2 ∧
      (b.2.right = true → (see b.2).back = none) := by
  let go (w : Bool) := trial rule m (s w) w
  have together (k : Nat) :
      (go false k).1 = (go true k).1 ∧ Hidden (go false k).2 (go true k).2 := by
    induction k with
    | zero => exact ⟨rfl,initial⟩
    | succ k ih =>
      obtain ⟨same,h⟩ := ih
      have eq := lock h
      let act (i : Nat) := (rule (go false i).1 (see (go false i).2)).2
      have after := eq.2 (act k) (act (k+1)) (safe (k+2))
      change (advance rule false (go false k)).1 = (advance rule true (go true k)).1 ∧
          Hidden (advance rule false (go false k)).2 (advance rule true (go true k)).2
      dsimp only [advance]
      rw [← same,← eq.1]
      exact ⟨rfl,after⟩
  have noRight {x y : State} (h : Hidden x y) :
      y.right = true → (see y).back = none := by
    cases h <;> intro e <;> first | rfl | exact Bool.noConfusion e
  exact ⟨(together n).1,(lock (together n).2).1,noRight (together n).2⟩

/-- Give arbitrary local memory, arbitrary timing of the first bypass,
and even the tags. With at most one extra piece, safety in the short
run alone rules out any local evidence of the long run. -/
theorem noSafeReport {M : Type} (rule : M → Visit → M × Bool) (m : M)
    (u v : Piece) (q : List Piece) (small : q = [] ∨ ∃ x, q = [x])
    (safe : ∀ n, (trial rule m (supply u v q) false n).2.stock ≠ []) (n : Nat) :
    let a := trial rule m (supply u v q) false n
    let b := trial rule m (supply u v q) true n
    a.1 = b.1 ∧ see a.2 = see b.2 ∧
      (b.2.right = true → (see b.2).back = none) := by
  refine blind rule m (fun _ => supply u v q) ?_ safe n
  rcases small with rfl | ⟨x,rfl⟩
  · exact .single u v none
  · exact .double u v x

/-- One transfer. Tick 7 fills the right cell for the first time.
Tick 8 has no waiting carrier at the gate. -/
def firstTry (u v x : Piece) (w : Bool) :=
  localStep w (localStep w (supply u v [x]))

theorem one (u v x : Piece) (w : Bool) :
    let s := firstTry u v x w
    see s = ⟨[v],false,some u⟩ ∧ meets (see s) = none ∧
    localStep w (localStep w s) = loop v u ∧
    see (send w true s) = ⟨[u],true,if w then some x else none⟩ ∧
    (if w then send w true s = alternating true u x v
          else (send w true (send w true s)).stock = []) := by
  cases w <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- If the first new right delivery really did land in a long cell,
a fixed bypass from tick 8 on maintains all three places, even with
only one extra carrier. The other case of one gives its price. -/
theorem risk (u v x : Piece) (n : Nat) :
    intact true (run true .bypass (send true true (firstTry u v x true)) n) = true := by
  have path (k : Nat) : ∃ r i j l,
      run true .bypass (send true true (firstTry u v x true)) k = alternating r i j l := by
    induction k with
    | zero => exact ⟨true,u,x,v,rfl⟩
    | succ k ih =>
      obtain ⟨r,i,j,l,h⟩ := ih
      exact ⟨!r,j,l,i,(congrArg (tick true .bypass) h).trans (turns r i j l)⟩
  obtain ⟨r,_,_,_,h⟩ := path n
  rw [h]
  cases r <;> rfl

/-- Two carriers in the queue and one occupying each cell. -/
def full (r : Bool) (i j k l : Piece) : State :=
  {alternating r i k l with stock := [i,j]}

def onward (s : State) (n : Nat) := Nat.repeat (localStep true) n s

theorem keep (r : Bool) (i j k l : Piece) (n : Nat) :
    intact true (onward (full r i j k l) n) = true := by
  have path (m : Nat) : ∃ p u v x y, onward (full r i j k l) m = full p u v x y := by
    induction m with
    | zero => exact ⟨r,i,j,k,l,rfl⟩
    | succ m ih =>
      obtain ⟨p,u,v,x,y,h⟩ := ih
      refine ⟨!p,v,x,y,u,?_⟩
      change localStep true (onward (full r i j k l) m) = _
      rw [h]
      cases p <;> rfl
  obtain ⟨p,_,_,_,_,h⟩ := path n
  rw [h]
  cases p <;> rfl

/-- Width on tick 6 cannot matter: the first delivery is left.
Only tick 7 assigns a lifetime to x. -/
def seventh (u v x y : Piece) (w : Bool) :=
  localStep w (localStep false (supply u v [x,y]))

theorem firstLanding (u v x y : Piece) (w : Bool) :
    localStep w (supply u v [x,y]) = ⟨[x,y,v],true,spare u,empty⟩ ∧
    seventh u v x y w = ⟨[y,v],false,last u,if w then spare x else last x⟩ := by
  cases w <;> exact ⟨rfl,rfl⟩

/-- Same transfer, same initial visits. Lengthen just before delivery
on tick 7, or one tick later. The first different visit is on tick 9.
The actual contact on tick 10 uses x after v has departed. -/
theorem apart (u v x y : Piece) (w : Bool) :
    let s := seventh u v x y w
    let t := localStep true s
    let z := localStep true t
    see s = ⟨[y,v],false,some u⟩ ∧
    see t = ⟨[v,u],true,if w then some x else none⟩ ∧
    (see z).back = some y ∧
    meets (see z) = (if w then some x else none) ∧
    (localStep true z).right = w := by
  have e := (firstLanding u v x y w).2
  rw [e]
  cases w <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Even if v arrives in a now long cell on tick 9, it is already
too late for this fixed rule. At tick 11 the left exchange is back. -/
theorem tooLate (u v x y : Piece) (w : Bool) :
    let s := seventh u v x y false
    let t := localStep w (localStep w s)
    t = ⟨[u],false,last y,if w then spare v else last v⟩ ∧
    localStep w (localStep w t) = loop u y := by
  rw [(firstLanding u v x y false).2]
  cases w <;> exact ⟨rfl,rfl⟩

/-- After a first short landing the next right delivery can already
be long. Its ability to wait is real but the earlier non-return has
used up the margin needed to test it without risking the short run. -/
def missed (u v x y : Piece) (w : Bool) :=
  localStep w (localStep w (seventh u v x y false))

theorem afterMiss {M : Type} (rule : M → Visit → M × Bool) (m : M)
    (u v x y : Piece)
    (safe : ∀ n, (trial rule m (missed u v x y false) false n).2.stock ≠ []) (n : Nat) :
    let a := trial rule m (missed u v x y false) false n
    let b := trial rule m (missed u v x y true) true n
    a.1 = b.1 ∧ see a.2 = see b.2 ∧
      (b.2.right = true → (see b.2).back = none) := by
  refine blind rule m (missed u v x y) ?_ safe n
  unfold missed
  rw [(tooLate u v x y false).1,(tooLate u v x y true).1]
  exact .waiting u y v

/-- On the very same two histories a bypass on tick 10 can recover
the live right carrier. It empties the queue on tick 11 if short. -/
theorem lastRisk (u v x y : Piece) (n : Nat) :
    intact true (run true .bypass (send true true (missed u v x y true)) n) = true ∧
    (send false true (send false true (missed u v x y false))).stock = [] := by
  unfold missed
  rw [(tooLate u v x y true).1,(tooLate u v x y false).1]
  exact ⟨risk y u v n,rfl⟩

/-- No source outside these two devices. The only new operation
moves the donor's last two queue entries, in order, to the receiver. -/
def give (s t : State) : State × State :=
  let n := s.stock.length - 2
  ({s with stock := s.stock.take n},{t with stock := t.stock ++ s.stock.drop n})

def donor (d : Piece) (q : List Piece) (n : Nat) :=
  onward (start (d::q)) n

private theorem donorThree (d : Piece) (q : List Piece) :
    donor d q 3 = ⟨d :: (q ++ [a]),true,spare c,last b⟩ := rfl

private theorem donorFour (d : Piece) (q : List Piece) :
    donor d q 4 = ⟨(q ++ [a]) ++ [b],false,last c,spare d⟩ := by
  change localStep true (donor d q 3) = _
  rw [donorThree]
  cases q <;> rfl

theorem returned (d : Piece) (q : List Piece) :
    (see (donor d q 3)).back = some b ∧
    (see (donor d q 4)).back = some c ∧
    (donor d q 5).stock = (q ++ [a]).tail ++ [b,c] := by
  have eq : donor d q 5 = localStep true (donor d q 4) := rfl
  rw [eq,donorThree,donorFour]
  have endPair (l : List Piece) : (l ++ [b]) ++ [c] = l ++ [b,c] := by
    induction l with
    | nil => rfl
    | cons p _ ih => exact congrArg (List.cons p) ih
  refine ⟨rfl,?_,?_⟩
  · cases q <;> rfl
  · rw [← endPair]
    cases q with
    | nil => rfl
    | cons p ps => cases ps <;> rfl

def transfer (d : Piece) (q : List Piece) (h : Piece) :=
  give (donor d q 5) (runFrom h false 5)

/-- The same gift from a four-carrier donor ends that exchange. From
a five-carrier donor the fixed rule leaves the left cell empty. -/
theorem cost (d e h : Piece) :
    let small := transfer d [] h
    let mid := transfer d [e] h
    small.2 = supply c a [b,c] ∧ mid.2 = small.2 ∧
    small.1.stock = [] ∧ onward small.1 2 = gone true ∧
    mid.1 = alternating true a d e ∧
    (onward mid.1 2).leftCell = empty := by
  unfold transfer
  have eq (q : List Piece) : donor d q 5 = localStep true (donor d q 4) := rfl
  rw [eq,eq,donorFour,donorFour,spent]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- A single transfer after tick five. Six initial carriers on the
long side leave it four in circulation, while the actual transferred
pair gives the depleted receiver four. No second transfer is needed
if the new right delivery on tick seven lands in a long cell. -/
theorem bothAgain (d e f h : Piece) (n : Nat) :
    let z := transfer d [e,f] h
    z.2 = supply c a [b,c] ∧
    intact true (onward z.1 n) = true ∧
    intact true (onward (localStep true (localStep false z.2)) n) = true := by
  have eq : transfer d [e,f] h = (full true f a d e,supply c a [b,c]) := by
    unfold transfer
    have step : donor d [e,f] 5 = localStep true (donor d [e,f] 4) := rfl
    rw [step,donorFour,spent]
    rfl
  rw [eq]
  exact ⟨rfl,keep true f a d e n,keep false c a c b n⟩

/-- Five are sufficient at the donor if its already long right cell
is served by alternating unconditionally after the transfer. -/
theorem donorBypass (d e h : Piece) (n : Nat) :
    intact true (run true .bypass (transfer d [e] h).1 n) = true := by
  rw [(cost d e h).2.2.2.2.1]
  exact risk a e d n

/-- Same initial systems, same size of transfer, same local contact
rule. Move only the handoff to the end of tick six. The new right
delivery now lands on tick eight. The recipients receive c and d. -/
theorem delayGift (d e f h : Piece) (n : Nat) :
    let z := give (donor d [e,f] 6) (runFrom h false 6)
    z.2 = supply a c [c,d] ∧
    intact true (onward z.1 n) = true ∧
    intact true (onward (localStep true (localStep false z.2)) n) = true := by
  have donorSix : donor d [e,f] 6 = ⟨[a,b,c,d],false,last e,spare f⟩ := by
    change localStep true (localStep true (donor d [e,f] 4)) = _
    rw [donorFour]
    rfl
  have receiverSix : runFrom h false 6 = loop a c := by
    change localStep false (runFrom h false 5) = _
    rw [spent]
    rfl
  rw [donorSix,receiverSix]
  exact ⟨rfl,keep false a b e f n,keep false d c a c n⟩

#print axioms spent
#print axioms closed
#print axioms noSafeReport
#print axioms one
#print axioms risk
#print axioms keep
#print axioms firstLanding
#print axioms apart
#print axioms tooLate
#print axioms afterMiss
#print axioms lastRisk
#print axioms returned
#print axioms cost
#print axioms bothAgain
#print axioms donorBypass
#print axioms delayGift

end ReturnReopen
