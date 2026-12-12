import ReturnPressure
import WornPaths

/-!
# What does an old path preserve if the signal goes dark?

The same return that acts on the vane touches one of two encounter
lines. A return through a bypass touches the second line. The rule for
choosing and the two possible routes are supplied. There is no writing
on a tick with no return. The cells start empty, and neither track has yet been used.

The right cell may start holding new arrivals for less time. A failure
of its contact can look identical at the fork. The observer's criterion
is ReturnPressure.Max, never an input to the process.
-/

namespace ReturnTrace

open ReturnPass Piece Cell ReturnPressure WornPaths

structure Site where
  field : ReturnPass.State
  paths : Paths

def returning (s : ReturnPass.State) :=
  !s.stock.isEmpty && (held (if s.right then s.rightCell else s.leftCell)).isSome

def go (wide bypass : Bool) (x : Site) : Site :=
  ⟨send wide bypass x.field, travel x.paths (returning x.field) bypass⟩

def pick (prefer connected : Bool) (x : Site) :=
  let contact := connected && pressure x.field
  if prefer then choose x.paths contact else contact

def step (prefer connected wide : Bool) (x : Site) :=
  go wide (pick prefer connected x) x

-- Neither outbound arrival alone can mark one route.
def emptyStart : Site := ⟨seed,pair false false⟩
def openAt (prefer : Bool) :=
  let f := step prefer true true
  f (f emptyStart)

theorem unmarked :
    ∃ p, Memory p none ∧ ∀ r, openAt r = ⟨first true,p⟩ := by
  let idlePath (q : Paths) := travel q false false
  have empty (q : Paths) (h : Memory q none) : Memory (idlePath q) none :=
    change h false false
  exact ⟨_,empty _ (empty _ (blank false false)),fun r => by cases r <;> rfl⟩

private def aligned (p : Paths) := Memory p none ∨ Memory p (some true)
private def mark (p : Paths) := travel p true true

private theorem next {p : Paths} (h : aligned p) : Memory (mark p) (some true) := by
  rcases h with a|a
  · have z := change a true true
    rw [direction a] at z
    exact z
  · have z := change a true true
    rw [direction a] at z
    exact z

private theorem crossing {p : Paths} (h : aligned p) (r w : Bool)
    {s : ReturnPass.State} (a : returning s = true) (c : pressure s = true) :
    step r true w ⟨s,p⟩ = ⟨send w true s,mark p⟩ := by
  have e : choose p true = true := by
    rcases h with z|z <;> exact direction z true
  have b : pick r true ⟨s,p⟩ = true := by
    change (if r then choose p (true && pressure s) else true && pressure s) = true
    rw [c]
    cases r
    · rfl
    · exact e
  unfold step
  rw [b]
  change (⟨send w true s,travel p (returning s) true⟩ : Site) = _
  rw [a]
  rfl

-- The early handoff, with the tags in their actual fourth-tick phase.
def fourthField (w : Bool) : ReturnPass.State :=
  ⟨[b],false,last c,if w then spare a else last a⟩

def twice (r w : Bool) (x : Site) :=
  step r true w (step r true true x)

private theorem firstPair {p : Paths} (h : aligned p) :
    Memory (mark (mark p)) (some true) ∧ ∀ r w,
      twice r w ⟨first true,p⟩ = ⟨fourthField w,mark (mark p)⟩ := by
  have a := next h
  refine ⟨next (.inr a),fun r w => ?_⟩
  unfold twice
  rw [crossing h r true (s := first true) rfl rfl]
  erw [crossing (.inr a) r w (s := alternating true .a .b .c) rfl rfl]
  cases w <;> rfl

-- Two directions and three actual tags return to their original phase
-- after six deliveries. Only the final arrival may be shorter lived.
def lap (r w : Bool) (x : Site) :=
  let f := step r true true
  step r true w (f (f (f (twice r true x))))

private theorem cycle {p : Paths} (h : aligned p) :
    ∃ q, Memory q (some true) ∧ ∀ r w,
      lap r w ⟨first true,p⟩ = ⟨first w,q⟩ := by
  obtain ⟨b,g⟩ := firstPair h
  have c := next (.inr b)
  have d := next (.inr c)
  have e := next (.inr d)
  have f := next (.inr e)
  refine ⟨_,f,?_⟩
  intro r w
  unfold lap
  dsimp only
  rw [g]
  erw [crossing (.inr b) r true (s := alternating false .b .c .a) rfl rfl]
  erw [crossing (.inr c) r true (s := alternating true .c .a .b) rfl rfl]
  erw [crossing (.inr d) r true (s := alternating false .a .b .c) rfl rfl]
  erw [crossing (.inr e) r w (s := alternating true .b .c .a) rfl rfl]
  cases w <;> rfl

def arrived (r w : Bool) (n : Nat) : Site :=
  lap r w (Nat.repeat (lap r true) n (openAt r))

/-- The entire two paths, phase, stock, and tags at the fork agree.
Every prefix is obtained by actual use, for any number of extra laps.
The final holding time is the only field difference. -/
theorem established (n : Nat) :
    ∃ p, Memory p (some true) ∧ ∀ r w, arrived r w n = ⟨first w,p⟩ := by
  induction n with
  | zero =>
    obtain ⟨p,h,u⟩ := unmarked
    obtain ⟨q,e,f⟩ := cycle (.inl h)
    refine ⟨q,e,fun r w => ?_⟩
    change lap r w (openAt r) = _
    rw [u,f]
  | succ n ih =>
    obtain ⟨p,h,u⟩ := ih
    obtain ⟨q,e,f⟩ := cycle (.inr h)
    refine ⟨q,e,fun r w => ?_⟩
    change lap r w (arrived r true n) = _
    rw [u,f]

/-- A wrong first decision cannot be repaired even by a scheduler
informed of everything afterwards. The continuation may depend on w. -/
def CanKeep (w b : Bool) := ∃ f, f 0 = b ∧ Max w f

theorem deadline (w b : Bool) : CanKeep w b ↔ b = w := by
  constructor
  · rintro ⟨f,a,h⟩
    exact a.symm.trans ((exactItinerary _ _).mp h 0)
  · intro e
    exact ⟨fun _ => w,e.symm,(exactItinerary _ _).mpr (fun _ => rfl)⟩

-- Even the paths themselves, not just the chosen direction, can be seen.
-- On the cells, occupancy and tags are visible. Time left comes only
-- through the contact. False is the value on a disconnected wire.
abbrev Panel := Paths × List Piece × Bool × Option Piece × Option Piece × Bool

def seen (connected : Bool) (x : Site) : Panel :=
  (x.paths,x.field.stock,x.field.right,held x.field.leftCell,held x.field.rightCell,
    connected && pressure x.field)

theorem collision (n : Nat) (r : Bool) :
    seen false (arrived r true n) = seen true (arrived r false n) ∧
    seen false (arrived r true n) = seen false (arrived r false n) := by
  obtain ⟨_,_,e⟩ := established n
  rw [e,e]
  exact ⟨rfl,rfl⟩

theorem noChoice (n : Nat) (r : Bool) (act : Panel → Bool) :
    ¬ (CanKeep true (act (seen false (arrived r true n))) ∧
       CanKeep false (act (seen true (arrived r false n)))) := by
  intro ok
  have a := (deadline _ _).mp ok.1
  rw [(collision n r).1] at a
  exact Bool.noConfusion (a.symm.trans ((deadline _ _).mp ok.2))

private theorem policy {p : Paths} (m : Memory p (some true)) (r j w : Bool) :
    pick r j ⟨first w,p⟩ = (if r then true else j && w) := by
  cases r
  · exact congrArg (fun a => j && a) (timing w).2.1
  · exact direction m _

theorem fork (n : Nat) (r j w : Bool) :
    CanKeep w (pick r j (arrived r w n)) ↔
      (r = true → w = true) ∧ (r = false → w = true → j = true) := by
  obtain ⟨_,m,e⟩ := established n
  rw [e,policy m]
  apply Iff.trans (deadline _ _)
  cases r <;> cases j <;> cases w <;> decide

def later (r j w : Bool) (n k : Nat) :=
  Nat.repeat (step r true w) k (step r j w (arrived r w n))

-- Even when the contact works again, the old preference has real force.
private theorem heldOpen {x : Site} (h : Memory x.paths (some true)) (w : Bool) :
    Memory (go w true x).paths (some true) := by
  have z := change h true (returning x.field)
  rw [direction h] at z
  change Memory (travel x.paths (returning x.field) true) (some true)
  cases a : returning x.field <;> rw [a] at z <;> exact z

/-- When the actual first choice leaves a solution, both physical
implementations here continue on the route attaining the full union. -/
theorem follows (r j w : Bool) (n : Nat)
    (ok : CanKeep w (pick r j (arrived r w n))) (k : Nat) :
    (later r j w n k).field = live w (k+1) := by
  have req := ((fork n r j w).mp ok).1
  have advance {x : Site} (i : Nat) (l : Bool)
      (state : x.field = live w i) (mem : r = true → Memory x.paths (some true))
      (b : pick r l x = w) :
      (step r l w x).field = live w (i+1) ∧
      (r = true → Memory (step r l w x).paths (some true)) := by
    have c := (exactItinerary _ _).mp (reachesUnion w) i
    unfold step
    rw [b]
    constructor
    · change send w w x.field = send w (pressure (live w i)) (live w i)
      rw [state,c]
    · intro t
      have e := req t
      cases e
      exact heldOpen (mem t) true
  have invariant (i : Nat) :
      (later r j w n i).field = live w (i+1) ∧
      (r = true → Memory (later r j w n i).paths (some true)) := by
    induction i with
    | zero =>
      obtain ⟨_,h,e⟩ := established n
      apply advance 0 j _ _ ((deadline _ _).mp ok)
      · rw [e]; rfl
      · rw [e]; exact fun _ => h
    | succ i ih =>
      apply advance _ true ih.1 ih.2
      generalize later r j w n i = z at ih ⊢
      unfold pick
      cases a : r with
      | false =>
        change (true && pressure z.field) = w
        rw [ih.1]
        exact (exactItinerary _ _).mp (reachesUnion w) (i+1)
      | true =>
        exact (direction (ih.2 a) (true && pressure z.field)).trans (req a).symm
  exact (invariant k).1

-- After bypassing at this short cell the next shipment goes
-- into an empty position. Even changing the read rule cannot help.
private theorem dry (r : Bool) (x : Site) (h : x.field = first false) (k : Nat) :
    (Nat.repeat (step r true false) (k+1) (go false true x)).field.stock = [] := by
  induction k with
  | zero =>
    let b := pick r true (go false true x)
    change (send false b (send false true x.field)).stock = []
    rw [h]
    cases b <;> rfl
  | succ k ih =>
    let y := Nat.repeat (step r true false) (k+1) (go false true x)
    change y.field.stock = [] at ih
    change (send false (pick r true y) y.field).stock = []
    unfold send tick
    rw [ih]

theorem emptySource (n k : Nat) :
    (later true true false n (k+1)).field.stock = [] := by
  obtain ⟨p,m,e⟩ := established n
  unfold later
  rw [e]
  have f : step true true false ⟨first false,p⟩ = go false true ⟨first false,p⟩ := by
    unfold step
    rw [policy m]
    rfl
  rw [f]
  exact dry true _ rfl k

/-- Obey a single spurious dark signal in the long setting. The
source recovers its exchange with the left. The right is already lost. -/
theorem lostRight (n k : Nat) :
    (later false false true n (k+1)).field = loop c a ∨
    (later false false true n (k+1)).field = loop a c := by
  induction k with
  | zero =>
    obtain ⟨_,_,e⟩ := established n
    change (step false true true (step false false true (arrived false true n))).field = _ ∨ _
    rw [e]
    exact .inl rfl
  | succ k ih =>
    change coupled true (later false false true n (k+1)).field = _ ∨
      coupled true (later false false true n (k+1)).field = _
    rcases ih with u|u
    · exact .inr (congrArg (coupled true) u)
    · exact .inl (congrArg (coupled true) u)

-- Suppose a failed connection is marked as such. One may revert
-- to the old path only when no reading is available.
def report (j : Bool) (x : Site) : Option Bool := if j then some (pressure x.field) else none
def fallback (j : Bool) (x : Site) := (report j x).getD (choose x.paths false)

theorem flagged (n : Nat) (r j w : Bool) :
    fallback j (arrived r w n) = (report j (arrived r w n)).getD true ∧
    (CanKeep w (fallback j (arrived r w n)) ↔ j = true ∨ w = true) := by
  obtain ⟨_,m,e⟩ := established n
  rw [e]
  unfold fallback
  rw [direction m]
  refine ⟨rfl,Iff.trans (deadline _ _) ?_⟩
  change (if j then some (pressure (first w)) else none).getD true = w ↔ _
  cases w <;> cases j <;> decide

-- The ordinary connected rule is direct. On a missing report only,
-- consult the trace. After this tick the contact works again.
def notified (j w : Bool) (n k : Nat) :=
  let x := arrived false w n
  Nat.repeat (step false true w) k (go w (fallback j x) x)

theorem notifiedFollows (n k : Nat) (j w : Bool) (one : j = true ∨ w = true) :
    (notified j w n k).field = live w (k+1) := by
  have ok := ((flagged n false j w).2.mpr one)
  have b : CanKeep w (pick false true (arrived false w n)) :=
    (fork _ _ _ _).mpr ⟨fun f => Bool.noConfusion f,fun _ _ => rfl⟩
  have e := follows false true w n b k
  unfold later step at e
  rw [(deadline _ _).mp b] at e
  unfold notified
  dsimp only
  rw [(deadline _ _).mp ok]
  exact e

theorem notifiedDry (n k : Nat) :
    (notified false false n (k+1)).field.stock = [] := by
  have a : fallback false (arrived false false n) = true := (flagged n false false false).1
  unfold notified
  dsimp only
  rw [a]
  apply dry
  obtain ⟨_,_,e⟩ := established n
  rw [e]

theorem stillBlind (n : Nat) (r : Bool) (act : Panel → Option Bool → Bool) :
    ¬ ∀ w, CanKeep w (act (seen false (arrived r w n)) (report false (arrived r w n))) := by
  intro ok
  have a := (deadline _ _).mp (ok true)
  change act (seen false (arrived r true n)) none = true at a
  rw [(collision n r).2] at a
  exact Bool.noConfusion (a.symm.trans ((deadline _ _).mp (ok false)))

/-! A shorter decision for a reader. The report at tick five is
explicitly missing in both cases. After the chosen action the contact
works again. Here the two visible cell tags agree at tick six even
though one system cannot ship again. -/

def fourth (r w : Bool) := twice r w (openAt r)

theorem sameCard (r : Bool) :
    (∃ p, Memory p (some true) ∧ ∀ w, fourth r w = ⟨fourthField w,p⟩) ∧
    seen false (fourth r true) = seen false (fourth r false) ∧
    report false (fourth r true) = none ∧ report false (fourth r false) = none := by
  obtain ⟨p,h,e⟩ := unmarked
  obtain ⟨m,t⟩ := firstPair (.inl h)
  unfold fourth
  rw [e,t,t]
  exact ⟨⟨_,m,t r⟩,rfl,rfl,rfl⟩

def fifth (w bypass : Bool) := send w bypass (fourthField w)
def sixth (w bypass : Bool) := coupled w (fifth w bypass)
def tags (s : ReturnPass.State) := (held s.leftCell,held s.rightCell)

theorem receipt :
    tags (sixth true true) = (some b,some c) ∧
    tags (sixth false true) = (some b,some c) ∧
    (sixth true true).stock = [a] ∧ (sixth false true).stock = [] ∧
    coupled false (sixth false true) = gone false ∧
    (∀ w, sixth w false = loop b c) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,fun w => by cases w <;> rfl⟩

/-- Even learning the truth immediately after the fifth tick cannot
undo either mistake. The sixth action cannot retrieve the lost piece. -/
theorem tooLate (choice : Bool) :
    (send true choice (fifth true false)).rightCell = empty ∧
    (send false choice (fifth false true)).stock = [] := by
  cases choice <;> exact ⟨rfl,rfl⟩

/-- With the contact restored, the two successful fifth choices
keep all jointly sustainable sites. Tags are free to rotate. -/
theorem cardContinues (n : Nat) :
    (∃ r u v z, Nat.repeat (coupled true) n (sixth true true) = alternating r u v z) ∧
    (∀ w, Nat.repeat (coupled w) n (sixth w false) = loop b c ∨
      Nat.repeat (coupled w) n (sixth w false) = loop c b) := by
  induction n with
  | zero =>
    refine ⟨⟨false,a,b,c,rfl⟩,fun w => .inl (receipt.2.2.2.2.2 w)⟩
  | succ n ih =>
    obtain ⟨⟨r,u,v,z,h⟩,g⟩ := ih
    constructor
    · refine ⟨!r,v,z,u,?_⟩
      exact (congrArg (coupled true) h).trans (by cases r <;> rfl)
    · intro w
      rcases g w with e|e
      · exact .inr (congrArg (coupled w) e)
      · exact .inl (congrArg (coupled w) e)

#print axioms unmarked
#print axioms established
#print axioms deadline
#print axioms collision
#print axioms noChoice
#print axioms fork
#print axioms follows
#print axioms emptySource
#print axioms lostRight
#print axioms flagged
#print axioms notifiedFollows
#print axioms notifiedDry
#print axioms stillBlind
#print axioms sameCard
#print axioms receipt
#print axioms tooLate
#print axioms cardContinues

end ReturnTrace
