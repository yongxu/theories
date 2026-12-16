import ProtectAfterLoss

/-!
After a loss outside the old menu, try removing active signals from a
reproducible incident. Tests are charged by EncounterEntry itself. The
search can see only the bill of an ordinary action. It does not receive a
list of possible explanations or get to inspect the world's hazard field.
Recheck via bash docs/design/direction-review/check_after_loss.sh --joint.
-/
namespace JointTrigger

open EncounterEntry

abbrev Row := List Nat
abbrev Outcome := Row → Bool

def signals (xs : Row) : AfterLoss.Signals := fun i => decide (i ∈ xs)
def event (f : Outcome) (xs : Row) : World := ⟨true, f xs, signals xs⟩

/-- Suppress feedback from protected incidents: a bill of one during
    protection is not evidence that the ordinary action would be safe. -/
def sample (f : Outcome) (s : ProcState) (xs : Row) : Option (Bool × ProcState) := do
  let z ← execStep s (.actuate (event f xs))
  match z.lastAct with
  | .normalOp => return (z.drawTotal - s.drawTotal == 6, z)
  | _ => none

/-- Test the rest of the incident without the next signal. Keep this
    signal exactly when its removal stopped the loss. -/
def reduceWith {S : Type} (read : S → Row → Option (Bool × S)) :
    Row → Row → S → Option (Row × S)
  | [], keep, s => some (keep, s)
  | i :: todo, keep, s => do
      let (hurts, z) ← read s (keep ++ todo)
      reduceWith read todo (if hurts then keep else keep ++ [i]) z

def discoverWith {S : Type} (read : S → Row → Option (Bool × S))
    (s : S) (xs : Row) : Option (Row × S) := do
  let (hurts, z) ← read s xs
  if hurts then reduceWith read xs [] z else none

def discover (f : Outcome) := discoverWith (sample f)

def Increasing (f : Outcome) : Prop :=
  ∀ a b, a ⊆ b → f a = true → f b = true

def Ordinary (f : Outcome) (s : ProcState) (xs : Row) : Prop :=
  ∀ ys, ys ⊆ xs → policyAct s (event f ys) = .normalOp

def Minimal (f : Outcome) (c : Row) : Prop :=
  f c = true ∧ ∀ ys, ys ⊆ c → f ys = true → c ⊆ ys

private def required (f : Outcome) (keep xs : Row) : Prop :=
  ∀ ys, ys ⊆ xs → f ys = true → keep ⊆ ys

private def pay (s : ProcState) (d : Nat) : ProcState :=
  { s with
    stepsLeft := s.stepsLeft - 1, reserve := s.reserve - d,
    drawTotal := s.drawTotal + d, lastAct := .normalOp }

private theorem measured (f : Outcome) (s : ProcState) (xs : Row)
    (ordinary : policyAct s (event f xs) = .normalOp) (time : 1 ≤ s.stepsLeft) :
    sample f s xs = some (f xs, pay s (if f xs then 6 else 1)) := by
  have t := (natLeBool_true_iff _ _).2 time
  unfold sample
  simp only [execStep, t, ordinary]
  simp only [actDraw, event]
  cases f xs <;> simp [pay]

/-- The cost refers to actual draws, even when the reserve hits zero. -/
structure Ledger (s z : ProcState) (steps spent : Nat) : Prop where
  time : z.stepsLeft + steps = s.stepsLeft
  draw : z.drawTotal = s.drawTotal + spent
  reserve : z.reserve = s.reserve - spent
  queue : z.queue = s.queue
  rules : z.installed = s.installed
  pending : z.pending = s.pending

private theorem earlier {s z : ProcState} {n d e : Nat}
    (h : Ledger (pay s e) z n d) (time : 1 ≤ s.stepsLeft) :
    Ledger s z (n+1) (e+d) := by
  obtain ⟨t, a, r, q, rules, pend⟩ := h
  simp only [pay] at t a r
  exact ⟨by omega, by omega, by omega, q, rules, pend⟩

private theorem search (f : Outcome) (up : Increasing f) (todo keep : Row) (s : ProcState)
    (ordinary : Ordinary f s (keep ++ todo)) (time : todo.length ≤ s.stepsLeft)
    (hurt : f (keep ++ todo) = true) (need : required f keep (keep ++ todo)) :
    ∃ c z d, reduceWith (sample f) todo keep s = some (c, z) ∧
      c ⊆ keep ++ todo ∧ Minimal f c ∧ Ledger s z todo.length d ∧
      d + 5 * c.length = 6 * todo.length + 5 * keep.length := by
  induction todo generalizing keep s with
  | nil =>
    rw [List.append_nil] at hurt need
    exact ⟨keep, s, 0, rfl, by simp, ⟨hurt, need⟩,
      ⟨rfl, rfl, by simp, rfl, rfl, rfl⟩, by simp⟩
  | cons i rest ih =>
    simp only [List.length_cons] at time ⊢
    have sub : keep ++ rest ⊆ keep ++ (i :: rest) := by
      intro j mem
      simp only [List.mem_append, List.mem_cons] at mem ⊢
      exact mem.imp_right Or.inr
    have one : 1 ≤ s.stepsLeft := by omega
    rw [reduceWith, measured f s _ (ordinary _ sub) one]
    cases e : f (keep ++ rest)
    · have eq : (keep ++ [i]) ++ rest = keep ++ (i :: rest) := by simp
      have req : required f (keep ++ [i]) (keep ++ (i :: rest)) := by
        intro ys part bad j mem
        rcases List.mem_append.mp mem with old | new
        · exact need ys part bad old
        · have same : j = i := by simpa using new
          subst j
          by_cases inside : i ∈ ys
          · exact inside
          · have misses : ys ⊆ keep ++ rest := by
              intro k hk
              rcases List.mem_append.mp (part hk) with left | right
              · exact List.mem_append.mpr (.inl left)
              rcases List.mem_cons.mp right with rfl | right
              · exact absurd hk inside
              · exact List.mem_append.mpr (.inr right)
            exact absurd (up ys _ misses bad) (by rw [e]; decide)
      obtain ⟨c,z,d,run,small,minimal,paid,price⟩ :=
        ih (keep ++ [i]) (pay s 1) (by rw [eq]; exact ordinary)
          (by simp only [pay]; omega) (eq.symm ▸ hurt) (by rw [eq]; exact req)
      rw [eq] at small
      simp only [List.length_append, List.length_cons, List.length_nil] at price
      exact ⟨c,z,1+d,run,small,minimal,earlier paid one,by omega⟩
    · obtain ⟨c,z,d,run,small,minimal,paid,price⟩ :=
        ih keep (pay s 6) (fun xs part => ordinary xs (List.Subset.trans part sub))
          (by simp only [pay]; omega) e
          (fun ys part => need ys (List.Subset.trans part sub))
      exact ⟨c,z,6+d,run,List.Subset.trans small sub,minimal,earlier paid one,by omega⟩

theorem discovery (f : Outcome) (up : Increasing f) (s : ProcState) (xs : Row)
    (ordinary : Ordinary f s xs) (hurt : f xs = true)
    (time : xs.length + 1 ≤ s.stepsLeft) :
    ∃ c z d, discover f s xs = some (c, z) ∧ c ⊆ xs ∧ Minimal f c ∧
      Ledger s z (xs.length + 1) (6 + d) ∧ d + 5 * c.length = 6 * xs.length := by
  have one : 1 ≤ s.stepsLeft := by omega
  obtain ⟨c,z,d,run,small,minimal,paid,price⟩ :=
    search f up xs [] (pay s 6) ordinary (by simp only [pay]; omega) hurt
      (fun _ _ _ => List.nil_subset _)
  unfold discover discoverWith
  rw [measured f s xs (ordinary _ (List.Subset.refl _)) one, hurt]
  exact ⟨c,z,d,run,small,minimal,earlier paid one,by simpa using price⟩

/-- The learner supplies a new test only. It does not copy any of the
    earlier installed rules into it. The two witnesses are retained visits. -/
def report (c : Row) (bad : World) : Submission :=
  ⟨5, fun w => c.all w.channels, worldSafeBase, bad⟩

theorem fires (c ys : Row) (bad : World) (f : Outcome) :
    (report c bad).query (event f ys) = true ↔ c ⊆ ys := by
  simp [report, event, signals, List.all_eq_true, List.subset_def]

theorem checked {f : Outcome} {c xs : Row} (base : f [] = false) (hurt : f xs = true)
    (small : c ⊆ xs) (minimal : Minimal f c) :
    verifyPasses canonicalObserver (report c (event f xs)) = true := by
  have hit := (fires c xs (event f xs) f).mpr small
  have miss : (report c (event f xs)).query worldSafeBase = false := by
    cases c with
    | nil => exact absurd minimal.1 (by rw [base]; decide)
    | cons => rfl
  change (match boolEq ((report c (event f xs)).query worldSafeBase) ((report c (event f xs)).query (event f xs)) with
    | true => false | false => f xs) = true
  rw [miss, hit, hurt]
  rfl

/-- For a monotonically harmful family the new test does not raise a
    false alarm, and no proper subcollection has the same guarantee. -/
theorem sound {c : Row} {f : Outcome} (up : Increasing f) (minimal : Minimal f c)
    (bad : World) :
    (∀ ys, (report c bad).query (event f ys) = true → f ys = true) ∧
    ∀ b, b ⊆ c → (∀ ys, (report b bad).query (event f ys) = true → f ys = true) → c ⊆ b := by
  exact ⟨fun ys hit => up c ys ((fires _ _ _ _).mp hit) minimal.1,
    fun b small safe => minimal.2 b small (safe b ((fires _ _ _ _).mpr (List.Subset.refl _)))⟩

open PendingEntry

/-- Starting just before the missed incident. The test price is paid
    from the same reserve that must finance verification and the next act. -/
theorem handoff (f : Outcome) (up : Increasing f) (s : ProcState) (xs : Row)
    (ordinary : Ordinary f s xs) (hurt : f xs = true) (base : f [] = false)
    (time : xs.length + 1 ≤ s.stepsLeft) (empty : s.queue = []) (clear : s.pending = none) :
    ∃ c z, discover f s xs = some (c, z) ∧ Minimal f c ∧
      (Together z (report c (event f xs)) ↔
        15 + 6 * xs.length ≤ s.reserve + 5 * c.length ∧ xs.length + 5 ≤ s.stepsLeft) := by
  obtain ⟨c,z,d,run,sub,minimal,paid,price⟩ := discovery f up s xs ordinary hurt time
  have valid := checked base hurt sub minimal
  have q := paid.queue.trans empty
  have p := paid.pending.trans clear
  refine ⟨c,z,run,minimal,?_⟩
  rw [togetherIff _ _ rfl (by simp [q, valid])]
  simp only [Fits, need, waiting, q, p, List.length_nil, queueCap, reserveFloor]
  have := paid.time
  have fuel := paid.reserve
  simp
  omega

/-! Replay an extension of the existing learning history. The first
    rule dealt with 0, the second with 1. The residual hazard has two
    minimal causes, signal 4 alone and the joint occurrence of 5 and 6. -/

def field (xs : Row) : Bool :=
  signals xs 0 || signals xs 1 || signals xs 4 || (signals xs 5 && signals xs 6)

theorem monotone : Increasing field := by
  intro xs ys sub
  simp only [field, signals, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rintro (((a | b) | c) | ⟨d,e⟩)
  · exact .inl (.inl (.inl (sub a)))
  · exact .inl (.inl (.inr (sub b)))
  · exact .inl (.inr (sub c))
  · exact .inr ⟨sub d, sub e⟩

def start := AfterLoss.restored .zeroTwo 17 7 false

theorem origin :
    AfterLoss.restore .zeroTwo 32 11 false = some start ∧
    start.reserve = 23 ∧ start.stepsLeft = 8 ∧
    Ordinary field start [4,5,6] := by
  refine ⟨AfterLoss.installed .zeroTwo 17 7 false, rfl, rfl, ?_⟩
  intro ys sub
  have off0 : 0 ∉ ys := fun h => absurd (sub h) (by decide)
  have off1 : 1 ∉ ys := fun h => absurd (sub h) (by decide)
  unfold start
  rw [AfterLoss.transfer]
  change policyAct (AfterLoss.intact .zeroTwo false) (event field ys) = _
  simp [policyAct, publicRead, event, AfterLoss.intact, matchesInstalled, install,
    entrant2Sub, AfterLoss.first, AfterLoss.cause, AfterLoss.Pair.left, signals,
    off0, off1, boolEq, worldRisk2, AfterLoss.scene, AfterLoss.alone]

def review (f : Outcome) (order : Row) : Option (Row × ProcState) := do
  let s ← AfterLoss.restore .zeroTwo 32 11 false
  discover f s order

def summary (f : Outcome) (order : Row) : Option (Row × Nat × Nat × Bool) := do
  let (c,z) ← review f order
  return (c, z.reserve, z.stepsLeft, openGate z (report c (event f order)))

/-- Same incident, same number of tests. A shorter rule can cost more
    because the visits on which a signal can be removed are expensive. -/
theorem orderMatters :
    event field [4,5,6] = event field [5,6,4] ∧
    summary field [4,5,6] = some ([5,6], 9, 4, true) ∧
    summary field [5,6,4] = some ([4], 4, 4, false) ∧
    Minimal field [5,6] ∧ Minimal field [4] := by
  have eq : signals [4,5,6] = signals [5,6,4] := by
    funext i
    simp [signals, or_comm, or_left_comm]
  refine ⟨?_, rfl, rfl, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩
  · change (⟨true,true,signals [4,5,6]⟩ : World) = ⟨true,true,signals [5,6,4]⟩
    rw [eq]
  · intro ys sub h
    have a : 0 ∉ ys := fun mem => absurd (sub mem) (by decide)
    have b : 1 ∉ ys := fun mem => absurd (sub mem) (by decide)
    have c : 4 ∉ ys := fun mem => absurd (sub mem) (by decide)
    simp [field, signals, a,b,c] at h
    simpa [List.cons_subset] using h
  · intro ys sub h
    have a : 0 ∉ ys := fun mem => absurd (sub mem) (by decide)
    have b : 1 ∉ ys := fun mem => absurd (sub mem) (by decide)
    have c : 5 ∉ ys := fun mem => absurd (sub mem) (by decide)
    simp [field, signals, a,b,c] at h
    simpa [List.cons_subset] using h

/-- Run the same search with an observer recording the actual inputs
    and charges. Only the Bool returned by sample determines the next test. -/
def recorded (f : Outcome) (s : ProcState × List AfterLoss.Receipt) (xs : Row) := do
  let (hit,z) ← sample f s.1 xs
  return (hit, z, s.2 ++ [AfterLoss.receipt s.1 z (signals xs)])

def traceBills (f : Outcome) (order : Row) :=
  (discoverWith (recorded f) (start, []) order).map fun p => p.2.2

def evidence : List AfterLoss.Receipt :=
  [⟨signals [4,5,6], 6⟩, ⟨signals [5,6], 6⟩, ⟨signals [6], 1⟩, ⟨signals [5], 1⟩]

/-- Enlarging the address list, even far beyond the original four,
    never gives a single-channel fit. -/
theorem noSingle (menu : List Nat) :
    traceBills field [4,5,6] = some evidence ∧ AfterLoss.fits menu evidence = [] := by
  refine ⟨rfl, ?_⟩
  induction menu with
  | nil => rfl
  | cons i tail ih =>
    by_cases a : i = 5
    · subst i
      exact ih
    by_cases b : i = 6
    · subst i
      exact ih
    unfold AfterLoss.fits at ih ⊢
    have m : signals [5,6] i = false := by simp [signals, a, b]
    simp only [List.filter_cons, evidence, List.all_cons, m] at ih ⊢
    simpa using ih

/-- Run the submitted rule, the canonical verifier and the act of
    installation on the endpoint of the tests. -/
def applyRule (f : Outcome) (order : Row) (deliver : Bool) : Option ProcState := do
  let (c,z) ← review f order
  runOps z [.submit (report c (event f order)), .verifyHead canonicalObserver,
    .applyRevision deliver]

def next (f : Outcome) (order : Row) (deliver : Bool) (ys : Row) :=
  (applyRule f order deliver).bind fun rev =>
    (execStep rev (.actuate (event f ys))).map fun z => (z.lastAct, z.reserve, z.stepsLeft)

theorem consequence :
    next field [4,5,6] true [5,6,7] = some (.protect, 5, 0) ∧
    next field [4,5,6] false [5,6,7] = some (.normalOp, 0, 0) ∧
    next field [4,5,6] true [5,7] = some (.normalOp, 5, 0) ∧
    next field [4,5,6] true [0] = some (.protect, 5, 0) ∧
    next field [4,5,6] true [1] = some (.protect, 5, 0) ∧
    next field [4,5,6] true [4] = some (.normalOp, 0, 0) ∧
    applyRule field [5,6,4] true = none := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Two explanations left open by the very same tests. -/
def withoutFour (xs : Row) : Bool :=
  signals xs 0 || signals xs 1 || (signals xs 5 && signals xs 6)

def inhibited (xs : Row) : Bool := field xs && !signals xs 7

theorem limits :
    Increasing withoutFour ∧
    traceBills withoutFour [4,5,6] = some evidence ∧
    review withoutFour [4,5,6] = review field [4,5,6] ∧
    withoutFour [4] = false ∧ field [4] = true ∧
    ¬ Increasing inhibited ∧
    traceBills inhibited [4,5,6] = some evidence ∧
    review inhibited [4,5,6] = review field [4,5,6] ∧
    inhibited [5,6,7] = false ∧
    next inhibited [4,5,6] true [5,6,7] = some (.protect, 5, 0) := by
  refine ⟨?_, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
  · intro xs ys sub
    simp only [withoutFour, signals, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    rintro ((a | b) | ⟨d,e⟩)
    · exact .inl (.inl (sub a))
    · exact .inl (.inr (sub b))
    · exact .inr ⟨sub d, sub e⟩
  · intro up
    have h := up [5,6] [5,6,7] (by decide) rfl
    exact Bool.noConfusion h

/-- Retain the two old positive examples as well as the answers to
    the four visits. No assumption that other signals have been listed. -/
def Compatible (f : Outcome) : Prop :=
  Increasing f ∧ f [0] = true ∧ f [1] = true ∧
  [f [4,5,6], f [5,6], f [6], f [5]] = evidence.map (fun r => r.charge == 6)

def upper (xs : Row) : Bool :=
  (xs.any fun i => i != 5 && i != 6) || (signals xs 5 && signals xs 6)

private theorem greatest : Compatible upper := by
  refine ⟨?_, rfl, rfl, rfl⟩
  intro xs ys sub
  simp only [upper, signals, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq]
  rintro (⟨i,mem,h⟩ | ⟨a,b⟩)
  · exact .inl ⟨i,sub mem,h⟩
  · exact .inr ⟨sub a,sub b⟩

private theorem bounds {f : Outcome} (h : Compatible f) (xs : Row) :
    (withoutFour xs = true → f xs = true) ∧ (f xs = true → upper xs = true) := by
  obtain ⟨up,old0,old1,record⟩ := h
  change [f [4,5,6], f [5,6], f [6], f [5]] = [true,true,false,false] at record
  simp only [List.cons.injEq, and_true] at record
  obtain ⟨_,joint,six,five⟩ := record
  constructor
  · simp only [withoutFour, signals, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    rintro ((a | b) | ⟨a,b⟩)
    · exact up [0] xs (by simpa using a) old0
    · exact up [1] xs (by simpa using b) old1
    · exact up [5,6] xs (by simp [List.cons_subset,a,b]) joint
  · intro bad
    by_cases out : ∃ i ∈ xs, i ≠ 5 ∧ i ≠ 6
    · obtain ⟨i,mem,a,b⟩ := out
      simp only [upper, Bool.or_eq_true, List.any_eq_true]
      exact .inl ⟨i,mem,by simp [a,b]⟩
    have must (i : Nat) (mem : i ∈ xs) : i = 5 ∨ i = 6 := by
      by_cases a : i = 5
      · exact .inl a
      exact .inr (Classical.byContradiction (fun b => out ⟨i,mem,a,b⟩))
    have need (i j : Nat) (other : f [j] = false)
        (cases : ∀ k ∈ xs, k = i ∨ k = j) : i ∈ xs := by
      apply Classical.byContradiction
      intro miss
      have sub : xs ⊆ [j] := fun {k} mem =>
        List.mem_singleton.mpr ((cases k mem).resolve_left (fun e => miss (e ▸ mem)))
      exact Bool.noConfusion (other.symm.trans (up _ _ sub bad))
    simp [upper, signals, need 5 6 six must, need 6 5 five (fun k mem => (must k mem).symm)]

/-- Exact scope on every future finite input. The two extremal worlds
    realize the same logged search, including its adaptive choice of visits. -/
theorem scope (xs : Row) :
    traceBills upper [4,5,6] = some evidence ∧
    ((∀ f, Compatible f → f xs = true) ↔ withoutFour xs = true) ∧
    ((∀ f, Compatible f → f xs = false) ↔ upper xs = false) := by
  have low : Compatible withoutFour := ⟨limits.1,rfl,rfl,rfl⟩
  refine ⟨rfl, ⟨fun h => h _ low, fun h _ fit => (bounds fit xs).1 h⟩,
    ⟨fun h => h _ greatest, ?_⟩⟩
  intro clear f fit
  cases e : f xs
  · rfl
  · exact Bool.noConfusion (clear.symm.trans ((bounds fit xs).2 e))

/-- The one observation that separates two compatible worlds consumes
    the slot for admission even on the cheap branch. -/
def askFour (f : Outcome) := do
  let (c,z) ← review f [4,5,6]
  let (hit,w) ← sample f z [4]
  return (hit, w.reserve, w.stepsLeft, openGate w (report c (event f [4,5,6])))

theorem oneMore :
    askFour field = some (true, 3, 3, false) ∧
    askFour withoutFour = some (false, 8, 3, false) := ⟨rfl, rfl⟩

/-- Suppose that a second participant supplies ProtectAfterLoss.fourth
    before the new incident. We pay for the report, and also for the
    protected visit. The next probe removes the already covered signal. -/
def equipped (extra : Nat) := do
  let s ← AfterLoss.restore .zeroTwo 32 (11 + extra) false
  runOps s (ProtectAfterLoss.admit ProtectAfterLoss.fourth)

def covered (f : Outcome) (extra : Nat) := do
  let s ← equipped extra
  execStep s (.actuate (event f [4,5,6]))

def residual (f : Outcome) (extra : Nat) := do
  let s ← covered f extra
  discover f s ([4,5,6].erase 4)

def united (f : Outcome) (extra : Nat) := do
  let (c,z) ← residual f extra
  let t := report c (event f ([4,5,6].erase 4))
  runOps z (ProtectAfterLoss.admit t)

def both (f : Outcome) (extra : Nat) (ys : Row) := do
  let w ← united f extra
  let a ← execStep w (.actuate (event f ys))
  return (a.lastAct, a.reserve, a.stepsLeft)

/-- Same starting resources as both field 3. Process the original incident
    first, then try to take the other person's report immediately after
    installing what we learned. -/
def delayed := do
  let s ← AfterLoss.restore .zeroTwo 32 14 false
  let (c,z) ← discover field s [4,5,6]
  let w ← runOps z (ProtectAfterLoss.admit (report c (event field [4,5,6])))
  return (w.reserve, w.stepsLeft, openGate w ProtectAfterLoss.fourth)

theorem shared :
    (equipped 0).bind (fun s => sample field s [4,5,6]) = none ∧
    (covered field 0).map (fun s => (s.lastAct, s.reserve, s.stepsLeft)) = some (.protect,19,4) ∧
    (residual field 0).map (fun p => (p.1, p.2.reserve, p.2.stepsLeft)) = some ([5,6],11,1) ∧
    both field 0 [5,6,7] = none ∧
    (residual field 3).map (fun p => (p.1, p.2.reserve, p.2.stepsLeft)) = some ([5,6],11,4) ∧
    delayed = some (6,4,false) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Conditional on the visitor's independently checked observation,
    what dangers do *all* remaining explanations have in common? -/
def Informed (f : Outcome) : Prop := Compatible f ∧ f [4] = true

/-- The protected visit contributes no hazard reading. After the two
    older examples and the witness for 4, only three ordinary bills remain. -/
theorem informedIff (f : Outcome) :
    Informed f ↔ Increasing f ∧ f [0] = true ∧ f [1] = true ∧ f [4] = true ∧
      f [5,6] = true ∧ f [6] = false ∧ f [5] = false := by
  unfold Informed Compatible
  have eq : evidence.map (fun r => r.charge == 6) = [true,true,false,false] := rfl
  simp only [eq, List.cons.injEq, and_true]
  constructor
  · rintro ⟨⟨up,a,b,_,joint,six,five⟩,four⟩
    exact ⟨up,a,b,four,joint,six,five⟩
  · rintro ⟨up,a,b,four,joint,six,five⟩
    exact ⟨⟨up,a,b,up [4] _ (by decide) four,joint,six,five⟩,four⟩

theorem withFourth (xs : Row) :
    (∀ f, Informed f → f xs = true) ↔ field xs = true := by
  refine ⟨fun h => h _ ⟨⟨monotone,rfl,rfl,rfl⟩,rfl⟩, ?_⟩
  intro hit f fit
  by_cases four : 4 ∈ xs
  · exact fit.1.1 [4] xs (by simpa using four) fit.2
  · apply (bounds fit.1 xs).1
    simpa [field, withoutFour, signals, four] using hit

theorem sameInstallation (f : Outcome) (fit : Informed f) : united f 3 = united field 3 := by
  obtain ⟨up,_,_,four,bc,c,b⟩ := (informedIff f).mp fit
  have abc := up [4] [4,5,6] (by decide) four
  have p : event f [4,5,6] = event field [4,5,6] := by unfold event; rw [abc]; rfl
  have q : event f [5,6] = event field [5,6] := by unfold event; rw [bc]; rfl
  have r : event f [6] = event field [6] := by unfold event; rw [c]; rfl
  have safe : f [] = false := by
    cases h : f []
    · rfl
    · exact Bool.noConfusion (b.symm.trans (up _ _ (List.nil_subset _) h))
  have t (hit : Bool) :
      event f (if hit then [] else [5]) = event field (if hit then [] else [5]) := by
    cases hit
    · change event f [5] = event field [5]
      unfold event; rw [b]; rfl
    · change event f [] = event field []
      unfold event; rw [safe]; rfl
  have e : ([4,5,6] : Row).erase 4 = [5,6] := rfl
  unfold united residual covered discover discoverWith
  simp only [e, sample, p, q, reduceWith, List.nil_append, List.append_nil, r, t]

private theorem adds (s : ProcState) (t : Submission) (w : World)
    (yes : t.query t.probeRisk = true) (healthy : publicRead w = true) :
    policyAct {s with installed := install t :: s.installed} w =
      bif t.query w then .protect else policyAct s w := by
  simp only [policyAct, healthy, matchesInstalled, install, yes]
  cases t.query w <;> rfl

/-- On any next visit the installed rules protect exactly for the
    common dangers. An additional danger in f costs five units more. -/
theorem allNext (f : Outcome) (fit : Informed f) (xs : Row) :
    both f 3 xs = some (bif field xs then (.protect,7,0)
      else (.normalOp, (bif f xs then 2 else 7), 0)) := by
  unfold both
  rw [sameInstallation f fit]
  let s := AfterLoss.restored .zeroTwo 17 10 false
  let a := {s with installed := install ProtectAfterLoss.fourth :: s.installed}
  let t := report [5,6] (event field [5,6])
  let b := {a with installed := install t :: a.installed}
  change some (policyAct b (event f xs),
    8 - actDraw (event f xs) (policyAct b (event f xs)), 0) = _
  rw [adds a t _ rfl rfl, adds s ProtectAfterLoss.fourth _ rfl rfl]
  unfold s
  rw [AfterLoss.transfer]
  simp only [t, report, List.all_cons, List.all_nil, Bool.and_true, event,
    ProtectAfterLoss.fourth, policyAct, publicRead, AfterLoss.intact, matchesInstalled,
    install, entrant2Sub, worldRisk2, AfterLoss.first, AfterLoss.scene, AfterLoss.alone,
    AfterLoss.cause, AfterLoss.Pair.left, field, Bool.false_eq_true, if_false]
  cases signals xs 0 <;> cases signals xs 1 <;> cases signals xs 4 <;>
    cases signals xs 5 <;> cases signals xs 6 <;> first | rfl | cases f xs <;> rfl

theorem exactAction (f : Outcome) (fit : Informed f) (xs : Row) :
    (both f 3 xs).map Prod.fst = some .protect ↔ ∀ g, Informed g → g xs = true := by
  rw [allNext f fit, withFourth]
  cases field xs <;> simp

theorem stillOpen :
    Informed upper ∧ upper [7] = true ∧ field [7] = false ∧
    both upper 3 [7] = some (.normalOp,2,0) ∧ both field 3 [7] = some (.normalOp,7,0) :=
  ⟨⟨greatest,rfl⟩,rfl,rfl,rfl,rfl⟩

#print axioms discovery
#print axioms fires
#print axioms checked
#print axioms sound
#print axioms handoff
#print axioms monotone
#print axioms origin
#print axioms orderMatters
#print axioms noSingle
#print axioms consequence
#print axioms limits
#print axioms scope
#print axioms oneMore
#print axioms shared
#print axioms informedIff
#print axioms withFourth
#print axioms sameInstallation
#print axioms allNext
#print axioms exactAction
#print axioms stillOpen

end JointTrigger
