import OpeningReport

/-!
Can A infer the hidden order from the phase inside a visit?
Keep the same opening up to C's last private payment. Even the four
raw central windows at each of A's next two visits can agree.
-/
namespace ClockEyes
open Dao.Core.LocalRegeneration EncounterTrace EncounterRenewal EncounterStart
open EncounterSuccession VoiceOverlap VoiceOrder VoiceSplit SoloClock
open BillAction OpeningReport

-- Track the phase of all three lines. In particular the unpaid case
-- keeps the phase of the twice-hit reference, not just its darkness.
def At (x : Three) (d p q r : Bool) :=
  Same x.pair.1 (shape d true p) ∧ Same x.pair.2 (fresh q) ∧ Same x.other (fresh r)

variable {x : Three} {d p q r : Bool}

private theorem phases (h : Valid d x) : ∃ i j k, At x d i j k := by
  obtain ⟨i,u⟩ := h.1.1
  obtain ⟨j,v⟩ := h.1.2.1
  obtain ⟨k,w⟩ := h.2.1
  cases d <;> exact ⟨i,j,k,u,v,w⟩

private theorem exchange (h : At x d p q r) : At (swap x) d p r q :=
  ⟨h.1,h.2.2,h.2.1⟩

private theorem tick (h : At x d p q r) : At (pause x) d (!p) (!q) (!r) :=
  ⟨idle h.1,h.2.1.step.trans (cycles q).1,h.2.2.step.trans (cycles r).1⟩

private theorem clean {s : Dao.Core.LocalRegeneration.State} {b i : Bool}
    (h : Same s (used b i)) : Same (renew s) (base b i) :=
  ((oneWrite h).2.2 (address s)).mpr rfl

-- Two ticks at a solo visit. The extra write can alter status but
-- the phases after those two ticks do not depend on who paid.
theorem close (h : At x d p q r) (pay : Bool) :
    At (closeSolo x pay) (!pay) p q r := by
  have f := h.2.1.remove [1,2] |>.step
  have u : Same (hit x.pair.2) (once (!q)) := f.trans (strikes q).1
  have v : Same (step (hit x.pair.2)) (once q) := by
    have k := u.step.trans (cycles (!q)).2.1
    rw [Bool.not_not] at k
    exact k
  have w : Same (hit (step x.pair.1)) (twice p) := by
    have k := post (idle h.1)
    rw [Bool.not_not] at k
    exact k
  have a : dark (central (hit x.pair.2)) = false := (oneWrite (m := false) u).1
  have b : dark (central (hit (step x.pair.1))) = true := (oneWrite (m := true) w).1
  have t : Same (step (step x.other)) (fresh r) := (tick (tick h)).2.2.trans
    (by rw [Bool.not_not]; exact fun _ => rfl)
  unfold At closeSolo hand visit
  dsimp only
  rw [unfoldVisit]
  have ord (z : Pair) : order true z = (z.2,z.1) := rfl
  rw [ord,ord]
  dsimp only
  rw [a,b]
  have aa := clean (b := false) v
  have bb := clean (b := true) w
  cases pay
  · exact ⟨w,aa,t⟩
  · exact ⟨bb,aa,t⟩

private theorem even (h : At x d p q r) {n : Nat} (e : ∃ k, n = 2*k) :
    At (wait n x) d p q r := by
  obtain ⟨k,rfl⟩ := e
  induction k with
  | zero => exact h
  | succ k ih =>
    have j := tick (tick ih)
    rw [Bool.not_not,Bool.not_not,Bool.not_not] at j
    rw [Nat.mul_succ]
    exact j

structure EvenPlan (t : SoloClock.Plan) : Prop where
  before : ∃ k, t.before = 2*k
  gap : ∃ k, t.gap = 2*k
  tail : ∃ k, t.tail = 2*k

theorem allEven (c : Shift) (a : Ticket) : EvenPlan (plan c a) := by
  refine ⟨⟨(plan c a).before / 2,?_⟩,⟨(plan c a).gap / 2,?_⟩,⟨(plan c a).tail / 2,?_⟩⟩
  all_goals cases c <;> cases a <;> rfl

abbrev Read := (Window × Window) × (Window × Window)

-- Both .look nodes of the existing solo visitor, in their local order.
def read (x : Pair) : Read :=
  let y := turn (order true x) true false
  (eyes y,eyes (turn y false true))

def standard (d p q : Bool) := read (shape d true p,fresh q)

private theorem raw (h : At x d p q r) : read x.pair = standard d p q := by
  have a := (h.2.1.remove [1,2]).step
  have b := h.1.step
  exact Prod.ext (Prod.ext a.central b.central)
    (Prod.ext a.step.central ((b.remove [1,2]).step.central))

-- Inspect the arguments of the very same two visits in SoloClock.row.
-- The second owner sees the remainder of the first owner's visit.
def first (z : Three) (t : SoloClock.Plan) := wait t.before z
def second (z : Three) (t : SoloClock.Plan) (b : Option Bool) :=
  let u := first z t
  swap (wait t.gap (closeSolo u (spend u b)))

theorem sameVisits (z : Three) (t : SoloClock.Plan) (b f : Option Bool) :
    let u := first z t
    let v := second z t b
    row z t b f = ⟨swap (wait t.tail (closeSolo v (spend v f))),
      (RememberLook.eyesAt u,RememberLook.eyesAt v),(cost u (spend u b),cost v (spend v f))⟩ := rfl

def views (z : Three) (t : SoloClock.Plan) (b : Bool) :=
  let y := (laps z t b).1.world
  ((read (first z t).pair,read (first y t).pair),
   (read (second z t (some (!b))).pair,read (second y t none).pair))

private theorem both (h : At x d p q r) {t : SoloClock.Plan} (u : EvenPlan t) (b : Bool) :
    views x t b =
      ((standard d p q,standard (!b) p q),(standard b p r,standard b p r)) := by
  have i := even h u.before
  have j := exchange (even (close i (!b)) u.gap)
  have k : At (laps x t b).1.world (!b) p q r := exchange (even (close j b) u.tail)
  have w := even k u.before
  have f : spend (first (laps x t b).1.world t) none = !b := by
    have signal : sees (first (laps x t b).1.world t) = b := by
      change right (step (wait t.before (laps x t b).1.world).pair.1) = b
      unfold right
      rw [w.1.step 1,w.1.step 2]
      cases b <;> cases p <;> rfl
    exact congrArg Bool.not signal
  have v := exchange (even (close w (!b)) u.gap)
  have jj : At (second x t (some (!b))) b p r q := by
    rw [Bool.not_not] at j
    exact j
  have vv : At (second (laps x t b).1.world t none) b p r q := by
    unfold second
    dsimp only
    rw [f]
    rw [Bool.not_not] at v
    exact v
  exact Prod.ext (Prod.ext (raw i) (raw w)) (Prod.ext (raw jj) (raw vv))

def own (z : Three) (c : Shift) (a : Ticket) (b : Bool) :=
  let t := plan c a
  if t.cFirst then (views (swap z) t b).2 else (views z t (!b)).1

-- A's two whole visits on every schedule. In a mixed early panel
-- the answer depends on the previous payment but these windows need not.
theorem detail (h : At x d p q r) (c : Shift) (a : Ticket) (b : Bool) :
    own x c a b =
      (standard (if (plan c a).cFirst then b else d) p q,standard b p q) := by
  unfold own
  dsimp only
  rw [both (exchange h) (allEven c a),both h (allEven c a),Bool.not_not]
  cases (plan c a).cFirst <;> rfl

-- Both worlds share the entire past through A's preceding solo.
-- C then decides privately whether to pay. Let the next shift vary.
def maintenance (h : Valid d x) (v : Consent) (m pay : Bool) : Past :=
  ⟨x,d,h,false,{v with c := pay},m⟩

theorem retainedPhase (h : Valid d x) (phase : At x d p q r) (v : Consent) (m pay : Bool) :
    At (start (maintenance h v m pay)) (!pay) (!p) (!q) (!r) :=
  exchange (close (exchange (close (tick phase) false)) pay)

-- Give A the preceding proposal, its actual visit windows, A's and B's
-- separate fees, elapsed ticks, its own two start times, both pairs of
-- uncompressed windows, and all current panels and bills. Timing of C's
-- visits and C's last private receipt are not in this packet.
structure File where
  proposal : Bool
  prior : Read
  previousFees : Fee
  elapsed : Nat
  times : Nat × Nat
  visits : Read × Read
  present : LearnContact.Panel × SoloClock.Note

def file (p : Past) (c : Shift) (a : Ticket) (b : Bool) : File :=
  let fees := ClockCost.raw p.world p.early p.agree p.damage
  let spent := ClockCost.ticks (act p.world p.early p.agree p.damage)
  let previous := if sign p.world p.early p.agree then
      (insert (enter p.world p.damage) 2 0).lines else pause p.world
  ⟨p.early,read previous.pair,(fees.1,fees.2.1),spent,
    (spent + aTime a,spent + 14 + aTime a),own (start p) c a b,current (start p) c a b⟩

-- On both sides the data available to A, including the phase, agree.
-- Even C's current public note has been included. This is a pair of
-- executions, not a change to a field in the record.
theorem privatePay (h : Valid d x) (v : Consent) (m : Bool) (a : Ticket) (b : Bool) :
    let last := maintenance h v m
    let look := fun pay => file (last pay) (matching b pay) a b
    let result := fun pay => answer (start (last pay)) (matching b pay) a b
    look false = look true ∧ result false = false ∧ result true = true := by
  obtain ⟨p,q,r,init⟩ := phases h
  have core (pay : Bool) :
      current (start (maintenance h v m pay)) (matching b pay) a b = ((note b).1,note b) ∧
      answer (start (maintenance h v m pay)) (matching b pay) a b = pay := by
    have e := overlap (maintenance h v m pay) a b
    have k : eligible (maintenance h v m pay) = pay :=
      congrArg (fun s : Score => s.2.2) (outcomes h {v with c := pay} m).2
    dsimp only at e
    rw [k] at e
    exact e
  have windows (pay : Bool) :
      own (start (maintenance h v m pay)) (matching b pay) a b =
        (standard b (!p) (!q),standard b (!p) (!q)) := by
    rw [detail (retainedPhase h init v m pay)]
    cases pay <;> cases b <;> cases a <;> rfl
  refine ⟨?_,(core false).2,(core true).2⟩
  unfold file
  dsimp only
  rw [windows,windows,(core false).1,(core true).1]
  rfl

#print axioms close
#print axioms allEven
#print axioms sameVisits
#print axioms detail
#print axioms retainedPhase
#print axioms privatePay
end ClockEyes
