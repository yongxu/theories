import ReturnTrace
import ReturnMeeting

/-!
# Can the worn paths add a choice at a common handoff time?

Start with three carriers. Any length, past return choices and right-cell
holding times are allowed. There is no refill. Only the
next choice is made with a missing report. The comparison of continuations
asks which places stay occupied from the handoff onwards. Then add a fourth carrier at the start.
-/

namespace ReturnHistory

open ReturnPass Piece Cell ReturnPressure WornPaths ReturnTrace

/-- No restriction to a particular reader, signal or schedule. -/
inductive Reached : Nat → Site → Prop where
  | start : Reached 0 emptyStart
  | next {n x} : Reached n x → (w b : Bool) → Reached (n+1) (go w b x)

-- k counts deliveries after the first two. To have all three places
-- occupied, each previous return except possibly the last had to bypass.
private def aim : Nat → Bool
  | 0 => false
  | k+1 => !aim k

private def roads : Nat → Bool → Paths
  | 0, _ => travel (travel emptyStart.paths false false) false false
  | k+1, r => travel (roads k (aim k)) true (if aim k then !r else r)

private def landing (w : Bool) (x : Piece) := if w then spare x else last x
private def both (phase r w : Bool) (x y z : Piece) : ReturnPass.State :=
  ⟨[x],r,if phase then spare y else last y,if phase then last z else landing w z⟩
private def one (side r w : Bool) (x y : Piece) : ReturnPass.State :=
  ⟨[x],r,if side then empty else spare y,if side then landing w y else empty⟩

private inductive Form : Nat → Site → Prop where
  | start : Form 0 emptyStart
  | first : Form 1 ⟨⟨[b,c],true,spare a,empty⟩,travel emptyStart.paths false false⟩
  | dry (n : Nat) (p : Paths) (r : Bool) (l v : Cell) : Form n ⟨⟨[],r,l,v⟩,p⟩
  | single (n : Nat) (p : Paths) (s r w : Bool) (x y : Piece) :
      Form n ⟨one s r w x y,p⟩
  | full (k : Nat) (u r w : Bool) (x y z : Piece) (h : aim k = u) :
      Form (k+2) ⟨both u r w x y z,roads k r⟩

private theorem advance {n x} (h : Form n x) (w b : Bool) :
    Form (n+1) (go w b x) := by
  cases h with
  | start => cases b <;> exact .first
  | first => cases b <;> exact .full 0 false false w c a .b rfl
  | dry n p r l v => cases b <;> exact .dry _ _ r (idle l) (idle v)
  | single n p s r t i j =>
    cases s <;> cases r
    · cases b <;> exact .single _ _ false _ true j i
    · cases b <;> exact .dry _ _ false (last j) (landing w i)
    · cases b <;> exact .dry _ _ true (spare i) (idle (landing t j))
    · cases t <;> cases b <;> exact .single _ _ true _ w j i
  | full k u r t i j z e =>
    cases u <;> cases r
    · cases t
      · cases b <;> exact .single _ _ false _ true j i
      · have step := Form.full (k+1) true b true j i z (by rw [aim,e]; rfl)
        rw [roads,e] at step
        cases b <;> exact step
    · cases t <;> cases b <;> exact .single _ _ true _ w z i
    · cases b <;> exact .single _ _ false _ true j i
    · have step := Form.full (k+1) false (!b) w z j i (by rw [aim,e]; rfl)
      rw [roads,e] at step
      cases b <;> exact step

private theorem shape {n x} (h : Reached n x) : Form n x := by
  induction h with
  | start => exact .start
  | next _ w b ih => exact advance ih w b

/-- The missing contact is marked as such. No unused lifetime or clock
is included. The receiver can even distinguish the three tags. -/
structure Card where
  stock : List Piece
  right : Bool
  leftTag : Option Piece
  rightTag : Option Piece

def card (s : ReturnPass.State) : Card :=
  ⟨s.stock,s.right,held s.leftCell,held s.rightCell⟩
def loaded (v : Card) := !v.stock.isEmpty && v.leftTag.isSome && v.rightTag.isSome

/-- Given the elapsed time at a full handoff, the vane alone determines
both entire paths, including their phases. -/
theorem reconstructed {n x} (h : Reached n x) (a : loaded (card x.field) = true) :
    x.paths = roads (n-2) x.field.right := by
  cases shape h with
  | full => rfl
  | single _ _ s _ _ _ _ =>
    cases s <;> exact Bool.noConfusion (show false = true from a)
  | _ => exact Bool.noConfusion (show false = true from a)

def runFrom (s : ReturnPass.State) (w f : Nat → Bool) : Nat → ReturnPass.State
  | 0 => s
  | k+1 => send (w k) (f k) (runFrom s w f k)

def keeps (s : ReturnPass.State) (w f : Nat → Bool) (i : Where) :=
  ∀ k, present (runFrom s w f k) i = true

/-- Is there *some* continuation after this first choice that keeps
every place that any continuation could keep throughout? -/
def Works (s : ReturnPass.State) (w : Nat → Bool) (b : Bool) :=
  ∃ f, f 0 = b ∧ ∀ g i, keeps s w g i → keeps s w f i

private theorem noReturn {s : ReturnPass.State} (w : Nat → Bool) (b : Bool)
    (e : send (w 0) false s = send (w 0) b s) : Works s w b → Works s w false := by
  rintro ⟨f,h,u⟩
  let f' : Nat → Bool := fun k => if k = 0 then false else f k
  have same (k : Nat) : runFrom s w f' k = runFrom s w f k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [runFrom,runFrom,ih]
      cases k with
      | zero => rw [h]; exact e
      | succ => rfl
  refine ⟨f',rfl,fun g i good k => ?_⟩
  rw [same]
  exact u g i good k

private theorem stayHome (side t : Bool) (x y : Piece) (w : Nat → Bool) :
    Works (one side side t x y) w false := by
  let s := one side side t x y
  let f := fun (_ : Nat) => false
  have atHome (k : Nat) : ∃ u i j, runFrom s w f k = one side side u i j := by
    induction k with
    | zero => exact ⟨t,x,y,rfl⟩
    | succ k ih =>
      obtain ⟨u,i,j,e⟩ := ih
      rw [runFrom,e]
      refine ⟨w k,j,i,?_⟩
      cases side <;> cases u <;> rfl
  refine ⟨f,rfl,fun g i good k => ?_⟩
  change present (runFrom s w f k) i = true
  obtain ⟨u,q,r,e⟩ := atHome k
  rw [e]
  have same : present (one side side u q r) i = present (one side side t x y) i := by
    cases i <;> cases side <;> cases u <;> cases t <;> rfl
  exact same.trans (good 0)

/-- A depleted field may have many different path histories. Whenever
any first decision admits a solution, the normal return does. -/
theorem otherCases {n x} (h : Reached n x) (a : loaded (card x.field) = false)
    (w : Nat → Bool) (b : Bool) : Works x.field w b → Works x.field w false := by
  cases shape h with
  | full _ u _ t _ _ _ =>
    cases u <;> cases t <;> exact Bool.noConfusion (show true = false from a)
  | single _ _ s r t i j =>
    cases s <;> cases r
    · exact fun _ => stayHome false t i j w
    · exact noReturn w b (by cases b <;> rfl)
    · exact noReturn w b (by cases b <;> rfl)
    · exact fun _ => stayHome true t i j w
  | _ => exact noReturn w b (by cases b <;> rfl)

def erase (act : Nat → Card → Paths → Bool) (n : Nat) (v : Card) :=
  if loaded v then act n v (roads (n-2) v.right) else false

/-- One replacement rule works uniformly for all histories and future
lifetimes, without seeing any path. This is about the handoff decision,
not a promise that a blind scheduler can later realize the continuation. -/
theorem eliminate (act : Nat → Card → Paths → Bool) {n x} (h : Reached n x)
    (w : Nat → Bool) :
    Works x.field w (act n (card x.field) x.paths) →
    Works x.field w (erase act n (card x.field)) := by
  unfold erase
  cases e : loaded (card x.field) with
  | false => exact otherCases h e w _
  | true =>
    rw [reconstructed h e]
    exact fun a => a

#print axioms reconstructed
#print axioms otherCases
#print axioms eliminate

/-! One additional carrier. Start with the same stock in both histories.
Right-hand lifetime is fixed throughout. One early observation affects
one actual return. At the end of tick seven that observation is not in
the incoming reader's possession. -/

def initial (d : Piece) : Site := ⟨ReturnMeeting.start [d],emptyStart.paths⟩
def third (d : Piece) (w : Bool) :=
  let f := go w false
  f (f (f (initial d)))

def observed (d : Piece) (w : Bool) := (card (third d w).field).rightTag.isSome

-- The same timing for both histories. A route has no effect on a tick
-- without a return. Only the route on tick four depends on a reading.
def complete (d : Piece) (w early : Bool) :=
  go w true (go w true (go w false (go w early (third d w))))
def handoff (d : Piece) (w : Bool) := complete d w (observed d w)
def target (d : Piece) (w : Bool) : ReturnPass.State := ⟨[a],false,last c,landing w d⟩
def shown (d : Piece) : Card := ⟨[a],false,some c,some d⟩

theorem sameRecord (d : Piece) (w : Bool) :
    observed d w = w ∧ (handoff d w).field = target d w ∧
    card (handoff d w).field = shown d ∧ report false (handoff d w) = none := by
  cases w <;> exact ⟨rfl,rfl,rfl,rfl⟩

/-- A read of the *inner* two sites on the normal route. A single
traversal leaves a light and a second extinguishes it. -/
def readPath (p : Paths) := !EncounterTrace.register p.1

open Dao.Core.LocalRegeneration EncounterRenewal

private def Tracks (x : Site) (k j : Level) (p : Bool) :=
  Same x.paths.1 (line k p) ∧ Same x.paths.2 (line j p)

private theorem write {x : Site} {k j : Level} {p : Bool}
    (h : Tracks x k j p) (w b a : Bool) (e : returning x.field = a) :
    Tracks (go w b x) (update k (a && !b)) (update j (a && b)) (!p) := by
  unfold Tracks go
  dsimp only
  rw [e]
  exact ⟨LearnContact.closed h.1 _, LearnContact.closed h.2 _⟩

private theorem levels (d : Piece) (w : Bool) :
    Tracks (handoff d w) (if w then .marked else .spent)
      (if w then .spent else .marked) true := by
  have s : Tracks (initial d) .new .new false := ⟨fun _ => rfl,fun _ => rfl⟩
  have start := write (write (write s w false false rfl)
    w false false rfl) w false true rfl
  rw [handoff,(sameRecord d w).1]
  cases w
  · have h := write start false false true rfl
    have k := write h false false true rfl
    exact write (write k false true true rfl) false true false rfl
  · have h := write start true true true rfl
    have k := write h true false false rfl
    exact write (write k true true true rfl) true true true rfl

theorem distinction (d : Piece) (w : Bool) :
    let p := (handoff d w).paths
    worn p.1 = true ∧ worn p.2 = true ∧
    (∀ cue, choose p cue = cue) ∧ readPath p = w := by
  obtain ⟨l,r⟩ := levels d w
  have a : worn (handoff d w).paths.1 = true := by
    unfold worn; rw [l 3,l 4]; cases w <;> rfl
  have b : worn (handoff d w).paths.2 = true := by
    unfold worn; rw [r 3,r 4]; cases w <;> rfl
  refine ⟨a,b,fun cue => ?_,?_⟩
  · unfold choose; rw [a,b]; rfl
  · unfold readPath EncounterTrace.register EncounterTrace.right
    rw [l 1,l 2]
    cases w <;> rfl

/-- Fix the fourth return to normal, even if b is still present. The
same visible card and the same hidden difference in time left recur,
but now even the two whole paths coincide. -/
theorem cut (d : Piece) :
    (∀ w, (complete d w false).field = target d w) ∧
    (complete d false false).paths = (complete d true false).paths := by
  exact ⟨fun w => by cases w <;> rfl,rfl⟩

#print axioms sameRecord
#print axioms distinction
#print axioms cut

/-! The target field is the same decision as ReturnPressure.first, up
to a relabelling. No injectivity of the tags is required. -/

private def paint (d : Piece) : Piece → Piece
  | .a => c
  | .b => d
  | .c => a

private def colour (d : Piece) : Cell → Cell
  | .empty => .empty
  | .last x => last (paint d x)
  | .spare x => spare (paint d x)

private def rename (d : Piece) (s : ReturnPass.State) : ReturnPass.State :=
  ⟨s.stock.map (paint d),s.right,colour d s.leftCell,colour d s.rightCell⟩

private theorem mapped (d : Piece) (q : List Piece) (p : Piece) :
    q.map (paint d) ++ [paint d p] = (q ++ [p]).map (paint d) := by
  induction q with
  | nil => rfl
  | cons x _ ih => exact congrArg (List.cons (paint d x)) ih

private theorem commutes (d : Piece) (s : ReturnPass.State) (w b : Bool) :
    send w b (rename d s) = rename d (send w b s) := by
  obtain ⟨q,r,l,v⟩ := s
  cases q with
  | nil => cases l <;> cases v <;> rfl
  | cons x q =>
    have push (p : Piece) (r : Bool) (l v : Cell) :
        (⟨q.map (paint d) ++ [paint d p],r,l,v⟩ : ReturnPass.State) =
        ⟨(q ++ [p]).map (paint d),r,l,v⟩ :=
      congrArg (fun s => (⟨s,r,l,v⟩ : ReturnPass.State)) (mapped d q p)
    cases r
    · cases l with
      | empty => cases b <;> cases v <;> rfl
      | last p | spare p =>
        cases b <;> cases v <;> exact push p _ _ _
    · cases v with
      | empty => cases b <;> cases w <;> cases l <;> rfl
      | last p | spare p =>
        cases b <;> cases w <;> cases l <;> exact push p _ _ _

private theorem survives (d : Piece) (s : ReturnPass.State) (i : Where) :
    present (rename d s) i = present s i := by
  obtain ⟨q,r,l,v⟩ := s
  cases i
  · cases q <;> rfl
  · cases l <;> rfl
  · cases v <;> rfl

theorem sameFuture (d : Piece) (w : Bool) (f : Nat → Bool) (k : Nat) :
    runFrom (target d w) (fun _ => w) f k = rename d (trace w f k) := by
  induction k with
  | zero => cases w <;> rfl
  | succ k ih => rw [runFrom,trace,ih,commutes]

private theorem carries (d : Piece) (w : Bool) (f : Nat → Bool) (i : Where) :
    keeps (target d w) (fun _ => w) f i ↔ stays w f i := by
  constructor <;> intro h k <;> have a := h k
  · rw [sameFuture,survives] at a
    exact a
  · rw [sameFuture,survives]
    exact a

theorem need (d : Piece) (w b : Bool) :
    Works (target d w) (fun _ => w) b ↔ b = w := by
  refine Iff.trans ?_ (deadline w b)
  constructor <;> rintro ⟨f,a,h⟩ <;> refine ⟨f,a,?_⟩
  · exact fun g i e => (carries d w f i).mp (h g i ((carries d w g i).mpr e))
  · exact fun g i e => (carries d w f i).mpr (h g i ((carries d w g i).mp e))

theorem pathEnough (d : Piece) (w : Bool) :
    let x := handoff d w
    Works x.field (fun _ => w) (readPath x.paths) ∧
    Works x.field (fun _ => w) (observed d w) := by
  dsimp only
  rw [(sameRecord d w).2.1]
  exact ⟨(need _ _ _).mpr (distinction d w).2.2.2,(need _ _ _).mpr (sameRecord d w).1⟩

theorem noCard (d : Piece) (act : Nat → Card → Option Bool → Bool) :
    ¬ ∀ w, let x := handoff d w
           Works x.field (fun _ => w) (act 7 (card x.field) (report false x)) := by
  intro h
  have forced (w : Bool) : act 7 (shown d) none = w := by
    obtain ⟨_,s,v,r⟩ := sameRecord d w
    have e := h w
    dsimp only at e
    rw [r,v,s] at e
    exact (need _ _ _).mp e
  exact Bool.noConfusion ((forced false).symm.trans (forced true))

theorem noPathsAfterCut (d : Piece) (act : Card → Paths → Bool) :
    ¬ ∀ w, let x := complete d w false
           Works x.field (fun _ => w) (act (card x.field) x.paths) := by
  intro h
  have forced (w : Bool) : act (shown d) (complete d w false).paths = w := by
    have e := h w
    dsimp only at e
    rw [(cut d).1 w] at e
    cases w <;> exact (need _ _ _).mp e
  have a := forced false
  rw [(cut d).2] at a
  exact Bool.noConfusion (a.symm.trans (forced true))

#print axioms sameFuture
#print axioms need
#print axioms pathEnough
#print axioms noCard
#print axioms noPathsAfterCut

/-- A different cut. Keep the observation, routes and the first six
ticks. Only the arrival on tick seven and later arrivals now use v. -/
def shifted (d : Piece) (w v : Bool) :=
  go v true (go w true (go w false (go w (observed d w) (third d w))))

theorem oldAndNew (d : Piece) (w v : Bool) :
    let x := shifted d w v
    x.paths = (handoff d w).paths ∧ card x.field = shown d ∧
    readPath x.paths = observed d w ∧
    (Works x.field (fun _ => v) (readPath x.paths) ↔ w = v) := by
  have f : (shifted d w v).field = target d v := by cases w <;> cases v <;> rfl
  have p : (shifted d w v).paths = (handoff d w).paths := rfl
  dsimp only
  rw [p,f,(distinction d w).2.2.2,(sameRecord d w).1]
  cases v <;> exact ⟨rfl,rfl,rfl,need _ _ _⟩

/-- Even adding a correct copy of the early observation and the time
cannot reveal a separately chosen change at the last arrival. -/
theorem independent (d : Piece) (w : Bool) (act : Nat → Card → Paths → Bool → Bool) :
    ¬ ∀ v, let x := shifted d w v
           Works x.field (fun _ => v) (act 7 (card x.field) x.paths (observed d w)) := by
  intro h
  have forced (v : Bool) : act 7 (shown d) (handoff d w).paths (observed d w) = v := by
    have a := h v
    obtain ⟨p,l,_⟩ := oldAndNew d w v
    have f : (shifted d w v).field = target d v := by cases w <;> cases v <;> rfl
    dsimp only at a
    rw [p,l,f] at a
    exact (need _ _ _).mp a
  exact Bool.noConfusion ((forced false).symm.trans (forced true))

#print axioms oldAndNew
#print axioms independent


/-- In this particular constant setting the reader can implement a
continuation: keep using the one bit read at handoff. No later reading
or information about the future is needed. -/
theorem repeatBit (d : Piece) (w : Bool) :
    let x := handoff d w
    ∀ g i, keeps x.field (fun _ => w) g i →
      keeps x.field (fun _ => w) (fun _ => readPath x.paths) i := by
  dsimp only
  rw [(sameRecord d w).2.1,(distinction d w).2.2.2]
  intro g i h
  exact (carries _ _ _ _).mpr ((exactItinerary w (fun _ => w)).mpr
    (fun _ => rfl) g i ((carries d w g i).mp h))

#print axioms repeatBit

end ReturnHistory
