import Diagnosis

/-!
Can the same processor recheck a learned conjunction without another
observer? The possible change now occurs after verification, one command
*before* installation. The earlier evidence is real, but may now be stale.
No announcement says whether the change happened. Only fresh visits are
resolved by the new law. Other operations use their ordinary fixed inputs.
-/

namespace Recheck

open EncounterEntry JointTrigger PendingEntry Diagnosis

/-- The ordinary history right through learning the conjunction, paying
    for submission and verification but leaving delivery undecided.
    The original resources are r+46 and t+24, as in AfterLoss.replay. -/
def arrive (r t : Nat) : Option ProcState := do
  let s ← AfterLoss.restore .zeroTwo (r+32) (t+14) false
  let e ← runOps s (ProtectAfterLoss.admit ProtectAfterLoss.fourth)
  let a ← execStep e (.actuate (event field [4,5,6]))
  let (c,z) ← discover field a ([4,5,6].erase 4)
  runOps z [.submit (report c (event field [5,6])), .verifyHead canonicalObserver]

def joint := report [5,6] (event field [5,6])

def desk (r t : Nat) : ProcState :=
  let s := AfterLoss.restored .zeroTwo 17 10 false
  { s with installed := install ProtectAfterLoss.fourth :: s.installed
           pending := some ⟨joint.query, true⟩
           reserve := r + 9, stepsLeft := t + 2, drawTotal := 37, lastAct := .normalOp }

private def paidFour (r t : Nat) : ProcState :=
  { desk r t with pending := none, reserve := r+20, stepsLeft := t+8, drawTotal := 26 }
private def afterVisit (r t : Nat) : ProcState :=
  { paidFour r t with reserve := r+19, stepsLeft := t+7, drawTotal := 27, lastAct := .protect }
private def learned (r t : Nat) : ProcState :=
  { paidFour r t with reserve := r+11, stepsLeft := t+4, drawTotal := 35 }

private theorem four (r t : Nat) :
    runOps (AfterLoss.restored .zeroTwo (r+17) (t+10) false)
      (ProtectAfterLoss.admit ProtectAfterLoss.fourth) = some (paidFour r t) := by
  rfl

private theorem tryRows (r t : Nat) :
    discover field (afterVisit r t) ([4,5,6].erase 4) = some ([5,6], learned r t) := by
  rfl

theorem paid (r t : Nat) :
    arrive r t = some (desk r t) ∧
    (desk r t).reserve = r + 9 ∧ (desk r t).stepsLeft = t + 2 ∧
    (desk r t).drawTotal = 37 ∧
    execStep (desk 0 t) (.applyRevision true) = united field (t+3) := by
  refine ⟨?_, rfl, rfl, rfl, ?_⟩
  · unfold arrive
    have act : execStep (paidFour r t) (.actuate (event field [4,5,6])) =
        some (afterVisit r t) := rfl
    rw [AfterLoss.installed .zeroTwo (r+17) (t+10) false]
    simp only [Bind.bind, Option.bind, four, act, tryRows]
    rfl
  · rw [(Diagnosis.reached t).1]
    rfl

/-- Reserve floor plus m matched units and steps. At m=4 the next
    qualified entrant can complete the original four operations. -/
def Finished (m : Nat) (k : Outcome) (z : ProcState) :=
  z.queue = [] ∧ z.pending = none ∧ 5 + m ≤ z.reserve ∧ m ≤ z.stepsLeft ∧
  ∀ xs, policyAct z (event k xs) = (bif k xs then .protect else .normalOp)

theorem handover {k : Outcome} {z : ProcState} (done : Finished 4 k z)
    (next : Submission) (pub : publicRead next.probeRisk = true)
    (valid : verifyPasses canonicalObserver next = true) : Together z next := by
  obtain ⟨empty, clear, money, time, _⟩ := done
  rw [togetherIff _ _ pub (by simp [empty, valid])]
  simp only [Fits, need, waiting, empty, clear, List.length_nil, queueCap, reserveFloor]
  exact ⟨by decide, money, time⟩

/-- A deterministic experiment can choose its next request from the
    entire state just returned. The environment's input is not returned. -/
inductive Plan where
  | stop (answer : Bool)
  | ask (q : Request) (next : ProcState → Plan)

def Allowed (direct : Bool) (s : ProcState) : Request → Prop
  | .inl _ => True
  | .inr xs => direct = true ∨ policyAct s (event field xs) = policyAct s (event eased xs)

def Wins (direct : Bool) (m : Nat) (k : Outcome) (truth : Bool) : Plan → ProcState → Prop
  | .stop answer, s => answer = truth ∧ Finished m k s
  | .ask q next, s => Allowed direct s q ∧
      ∃ z, execStep s (resolve k q) = some z ∧ Wins direct m k truth (next z) z

/-- When the original danger is still present, a promise to the
    submitter may require the verified rule to stay continuously
    pending or installed. The old record does not authenticate a name. -/
def Kept (s : ProcState) :=
  s.pending = some ⟨joint.query, true⟩ ∨ install joint ∈ s.installed

def Keeps : Plan → ProcState → Prop
  | .stop _, s => Kept s
  | .ask q next, s => Kept s ∧ ∀ a, execStep s (resolve field q) = some a → Keeps (next a) a

private def Blind (s : ProcState) := ∀ xs,
  AfterLoss.label s (event field xs) = AfterLoss.label s (event eased xs)

private theorem shown {p s} (h : Keeps p s) : Kept s := by
  cases p with
  | stop => exact h
  | ask => exact h.1

private theorem memberHit {u : InstalledRule} {rs : List InstalledRule} {w : World}
    (member : u ∈ rs) (hit : u.query w = u.triggerVal) :
    matchesInstalled rs w = true := by
  induction rs with
  | nil => simp at member
  | cons a l ih =>
    rcases List.mem_cons.mp member with e | m
    · subst a; exact matchesInstalled_cons_hit _ _ _ hit
    · rw [matchesInstalled, ih m]
      cases boolEq (a.query w) a.triggerVal <;> rfl

private theorem keptBlind {a b op} (step : execStep a op = some b)
    (old : Blind a) (kept : Kept b) : Blind b := by
  have move : b.installed = a.installed ∨ b.pending = none := by
    cases op <;> simp only [execStep] at step <;>
      (repeat' split at step) <;> cases step <;> simp
  rcases move with e | empty
  · intro xs
    unfold AfterLoss.label
    rw [e]; exact old xs
  have member : install joint ∈ b.installed := kept.resolve_left (by simp [empty])
  intro xs
  by_cases eq : field xs = eased xs
  · simp only [event, eq]
  have live : (signals xs 5 && signals xs 6) = true := by
    cases h : (signals xs 5 && signals xs 6)
    · exact False.elim (eq (by simp [field, eased, h]))
    · rfl
  have hit (k : Outcome) :
      (install joint).query (event k xs) = (install joint).triggerVal := by
    simpa only [install, joint, report, event, List.all_cons, List.all_nil, Bool.and_true]
      using live
  exact (memberHit member (hit field)).trans (memberHit member (hit eased)).symm

def Can (direct keep : Bool) (m r t : Nat) :=
  ∃ plan, Wins direct m field true plan (desk r t) ∧
    Wins direct m eased false plan (desk r t) ∧ (keep = true → Keeps plan (desk r t))

private theorem suffix {d m k b p s} (w : Wins d m k b p s) :
    ∃ ops z, runOps s ops = some z ∧ Finished m k z := by
  induction p generalizing s with
  | stop => exact ⟨[], s, rfl, w.2⟩
  | ask q next ih =>
    obtain ⟨_, a, step, rest⟩ := w
    obtain ⟨ops,z,path,done⟩ := ih a rest
    exact ⟨resolve k q :: ops, z, by rw [runOps, step]; exact path, done⟩

/-- Until the first different return, both controllers must issue the
    same requests. We only need the costly world's continuation. -/
private theorem firstSplit {d m p s} {keep : Bool} (a : Wins d m field true p s)
    (b : Wins d m eased false p s)
    (preserve : keep = true → Keeps p s) (blind : keep = true → Blind s) :
    ∃ (ops : List ProcOp) (y : ProcState) (xs : Row) (u v : ProcState),
      runOps s ops = some y ∧ (keep = true → Blind y) ∧ Allowed d y (.inr xs) ∧
      execStep y (.actuate (event field xs)) = some u ∧
      execStep y (.actuate (event eased xs)) = some v ∧ u ≠ v ∧
      ∃ tail z, runOps u tail = some z ∧ Finished m field z := by
  induction p generalizing s with
  | stop => exact Bool.noConfusion (a.1.symm.trans b.1)
  | ask q next ih =>
    obtain ⟨grant, u, ha, wa⟩ := a
    obtain ⟨_, v, hb, wb⟩ := b
    by_cases eq : u = v
    · subst v
      obtain ⟨ops,y,xs,l,r,h,rest⟩ := ih u wa wb
        (fun h => (preserve h).2 u ha)
        (fun h => keptBlind ha (blind h) (shown ((preserve h).2 u ha)))
      exact ⟨resolve field q :: ops,y,xs,l,r,by rw [runOps,ha]; exact h,rest⟩
    cases q with
    | inl op => exact absurd (Option.some.inj (ha.symm.trans hb)) eq
    | inr xs => exact ⟨[],s,xs,u,v,rfl,blind,grant,ha,hb,eq,suffix wa⟩

/-- The first two commands may reuse an existing pending report. They
    cannot replace it AND start using a new source of observations. -/
private def Plain (s : ProcState) := ∀ x, s.pending = some x → ∀ xs,
  x.query (event field xs) = x.query (event eased xs)

private theorem stillPlain {a b op} (step : execStep a op = some b)
    (blind : Blind a) (plain : Plain a) :
    Blind b ∧ (a.queue = [] → Plain b) := by
  cases op with
  | submit t =>
    cases g : openGate a t <;> simp only [execStep,g,reduceCtorEq,Option.some.injEq] at step
    subst b
    exact ⟨blind, fun _ => plain⟩
  | actuate w =>
    cases g : natLeBool 1 a.stepsLeft <;> simp only [execStep,g,reduceCtorEq,Option.some.injEq] at step
    subst b
    exact ⟨blind, fun _ => plain⟩
  | verifyHead o =>
    cases g : natLeBool 1 a.reserve <;> simp only [execStep,g,reduceCtorEq] at step
    cases t : natLeBool 1 a.stepsLeft <;> simp only [t,reduceCtorEq] at step
    cases q : a.queue with
    | nil => simp [q] at step
    | cons h l =>
      cases v : verifyPasses o h <;> simp only [q,v,Option.some.injEq] at step <;>
        subst b <;> exact ⟨blind, by simp⟩
  | applyRevision yes =>
    cases g : natLeBool 1 a.reserve <;> simp only [execStep,g,reduceCtorEq] at step
    cases t : natLeBool 1 a.stepsLeft <;> simp only [t,reduceCtorEq,Option.some.injEq] at step
    subst b
    refine ⟨?_, by simp [Plain]⟩
    cases yes with
    | false => exact blind
    | true =>
      intro xs
      cases e : a.pending with
      | none => simpa only [AfterLoss.label,e] using blind xs
      | some x =>
        have h := blind xs
        unfold AfterLoss.label at h
        simp only [AfterLoss.label, matchesInstalled, plain x e xs, h]

private theorem short {r t : Nat} {s : ProcState} {ops : List ProcOp}
    (run : runOps (desk r t) ops = some s) (quick : ops.length < 3) :
    ∀ xs, policyAct s (event field xs) = policyAct s (event eased xs) := by
  have blind : Blind (desk r t) := fun _ => rfl
  have plain : Plain (desk r t) := by
    intro x e xs
    change some ⟨joint.query, true⟩ = some x at e
    cases Option.some.inj e
    rfl
  have endBlind : Blind s := by
    have path := runOps_implies_reachable run
    cases path with
    | nil => exact blind
    | cons first more =>
      have b := stillPlain first blind plain
      cases more with
      | nil => exact b.1
      | cons second rest =>
        cases rest with
        | nil => exact (stillPlain second b.1 (b.2 rfl)).1
        | cons => simp at quick; omega
  intro xs
  have h := endBlind xs
  unfold AfterLoss.label at h
  unfold policyAct
  rw [h]
  rfl

private theorem hasTime {a z : ProcState} {op : ProcOp} (h : execStep a op = some z) :
    1 ≤ a.stepsLeft := by
  cases op with
  | submit t =>
    cases g : openGate a t <;> simp only [execStep,g,reduceCtorEq] at h
    have := (openGate_components g).2.2
    omega
  | actuate w =>
    cases time : natLeBool 1 a.stepsLeft <;> simp only [execStep,time,reduceCtorEq] at h
    exact (natLeBool_true_iff _ _).1 time
  | verifyHead o | applyRevision o =>
    cases g : natLeBool 1 a.reserve <;> simp only [execStep,g,reduceCtorEq] at h
    cases time : natLeBool 1 a.stepsLeft <;> simp only [time,reduceCtorEq] at h
    exact (natLeBool_true_iff _ _).1 time

private theorem difference {a u v : ProcState} {xs : Row}
    (x : execStep a (.actuate (event field xs)) = some u)
    (y : execStep a (.actuate (event eased xs)) = some v) (split : u ≠ v)
    (same : policyAct a (event field xs) = policyAct a (event eased xs)) :
    field xs = true ∧ policyAct u (event field xs) = .normalOp ∧
    u.reserve = a.reserve - 6 ∧ u.stepsLeft = a.stepsLeft - 1 := by
  have diff : field xs ≠ eased xs := by
    intro eq
    have h : event field xs = event eased xs := by simp only [event, eq]
    rw [h] at x
    exact split (Option.some.inj (x.symm.trans y))
  have risk : field xs = true := by
    change (eased xs || _) = true
    change (eased xs || _) ≠ eased xs at diff
    cases b : eased xs <;> simp [b] at diff ⊢
    exact diff
  have hit : (event field xs).hazard = true := risk
  have time := (natLeBool_true_iff _ _).2 (hasTime x)
  simp only [execStep, time, Option.some.injEq, ← same] at x y
  subst u v
  have ordinary : policyAct a (event field xs) = .normalOp := by
    cases e : policyAct a (event field xs) with
    | normalOp => rfl
    | protect => exfalso; apply split; simp only [e, actDraw]
    | retreat =>
      unfold policyAct at e
      cases h : matchesInstalled a.installed (event field xs) <;>
        simp [event, publicRead] at h e <;> simp [h] at e
  exact ⟨risk,ordinary,by simp [ordinary,actDraw,hit],rfl⟩

private theorem lower {d keep m r t} (can : Can d keep m r t) :
    (m+3 ≤ r ∧ m ≤ t) ∨ (d = true ∧ keep = false ∧ m ≤ r ∧ m+2 ≤ t) := by
  obtain ⟨plan,w,v,holds⟩ := can
  obtain ⟨ops,a,xs,u,b,pre,keepBlind,allowed,same,other,split,tail,z,post,done⟩ :=
    firstSplit w v holds (fun _ _ => rfl)
  have time := hasTime same
  obtain ⟨fuel,clock⟩ := BeforeDelivery.costs pre
  change a.reserve ≤ r + 9 - ops.length at fuel
  change a.stepsLeft ≤ t + 2 - ops.length at clock
  obtain ⟨fuel',clock'⟩ := BeforeDelivery.costs post
  obtain ⟨_,_,left,rest,correct⟩ := done
  by_cases eq : policyAct a (event field xs) = policyAct a (event eased xs)
  · left
    obtain ⟨hit,ordinary,loss,tick⟩ := difference same other split eq
    cases tail with
    | nil =>
      change some u = some z at post
      cases Option.some.inj post
      have wrong := correct xs
      rw [ordinary, hit] at wrong
      contradiction
    | cons op tail =>
      have tick' : 1 ≤ u.stepsLeft := by
        cases cur : execStep u op with
        | none => simp [runOps,cur] at post
        | some c => exact hasTime cur
      simp only [List.length_cons] at fuel' clock'
      omega
  · right
    have how : d = true := Or.resolve_right allowed eq
    have long : 3 ≤ ops.length := by
      exact Nat.le_of_not_lt (fun quick => eq (short pre quick xs))
    have spent := BeforeDelivery.costs
      (show runOps a [.actuate (event field xs)] = some u by rw [runOps,same]; rfl)
    simp only [List.length_cons,List.length_nil] at spent
    have drop : keep = false := by
      cases keep with
      | false => rfl
      | true =>
        have h := keepBlind rfl xs
        unfold AfterLoss.label at h
        apply False.elim; apply eq
        unfold policyAct
        rw [h]; rfl
    exact ⟨how,drop,by omega,by omega⟩

/-- No direct sensor. Use the pending decision and pay for one ordinary
    retest. Its actual bill determines whether to install or to clear. -/
def checkBill : Plan :=
  .ask (.inr [5,6]) fun z =>
    let hit := z.drawTotal - 37 == 6
    .ask (.inl (.applyRevision hit)) fun _ => .stop hit

private def bill (r t : Nat) (hit : Bool) :=
  { desk r t with reserve := r + (bif hit then 3 else 8), stepsLeft := t + 1,
                  drawTotal := bif hit then 43 else 38 }

private def settled (r t : Nat) (hit : Bool) :=
  { bill r t hit with
    reserve := r + (bif hit then 2 else 7), stepsLeft := t,
    pending := none, drawTotal := bif hit then 44 else 39,
    installed := bif hit then install joint :: (desk r t).installed else (desk r t).installed }

private theorem adding (z : ProcState) (u : Submission) (k : Outcome) (xs : Row)
    (yes : u.query u.probeRisk = true) :
    policyAct {z with installed := install u :: z.installed} (event k xs) =
      bif u.query (event k xs) then .protect else policyAct z (event k xs) := by
  simp only [policyAct, event, publicRead, matchesInstalled, install, yes]
  cases u.query ⟨true, k xs, signals xs⟩ <;> rfl

private theorem before (r t : Nat) (k : Outcome) (xs : Row) :
    policyAct (desk r t) (event k xs) = (bif eased xs then .protect else .normalOp) := by
  let s := AfterLoss.restored .zeroTwo 17 10 false
  have h := AfterLoss.transfer .zeroTwo 17 10 false (event k xs)
  change policyAct {s with installed := install ProtectAfterLoss.fourth :: s.installed}
    (event k xs) = _
  rw [adding s ProtectAfterLoss.fourth k xs rfl]
  unfold s
  rw [h]
  simp only [ProtectAfterLoss.fourth, policyAct, event, publicRead, AfterLoss.intact,
    matchesInstalled, install, entrant2Sub, worldRisk2, AfterLoss.first, AfterLoss.scene,
    AfterLoss.alone, AfterLoss.cause, AfterLoss.Pair.left, eased, Bool.false_eq_true, if_false]
  cases signals xs 0 <;> cases signals xs 1 <;> cases signals xs 4 <;> rfl

theorem byBill (d : Bool) (m r t : Nat) (fuel : m+3 ≤ r) (time : m ≤ t) :
    Wins d m field true checkBill (desk r t) ∧ Wins d m eased false checkBill (desk r t) := by
  constructor
  · refine ⟨Or.inr rfl, bill r t true, rfl, trivial, settled r t true, rfl, rfl, rfl, rfl, ?_, time, ?_⟩
    · change 5 + m ≤ r + 2
      omega
    · exact Diagnosis.decision 0 field
  · refine ⟨Or.inr rfl, bill r t false, rfl, trivial, settled r t false, rfl, rfl, rfl, rfl, ?_, time, ?_⟩
    · change 5 + m ≤ r + 7
      omega
    · exact before r t eased

/-- The original interface also accepts a query that reads the true
    hazard. Checking it overwrites the pending conjunction. A new input
    is still needed for an explicit diagnosis, even with this capability. -/
def instrument : Plan :=
  .ask (.inl (.submit (ProtectAfterLoss.oracle .zeroTwo))) fun _ =>
  .ask (.inl (.verifyHead canonicalObserver)) fun _ =>
  .ask (.inl (.applyRevision true)) fun _ =>
  .ask (.inr [5,6]) fun z =>
    .stop (match z.lastAct with | .protect => true | _ => false)

private def queued (r t : Nat) :=
  { desk r (t+2) with
    queue := [ProtectAfterLoss.oracle .zeroTwo], reserve := r+8, stepsLeft := t+3, drawTotal := 38 }

private def verified (r t : Nat) :=
  { desk r t with
    pending := some ⟨World.hazard,true⟩, reserve := r+7, drawTotal := 39 }

private def fitted (r t : Nat) :=
  { desk r t with
    pending := none, reserve := r+6, stepsLeft := t+1, drawTotal := 40
    installed := install (ProtectAfterLoss.oracle .zeroTwo) :: (desk r t).installed }

private def readBack (r t : Nat) (a : Act) :=
  { fitted r t with reserve := r+5, stepsLeft := t, drawTotal := 41, lastAct := a }

private theorem current (r t : Nat) (a : Act) (k : Outcome)
    (was : ∀ xs, eased xs = true → k xs = true) (xs : Row) :
    policyAct (readBack r t a) (event k xs) = (bif k xs then .protect else .normalOp) := by
  let h := ProtectAfterLoss.oracle .zeroTwo
  let s := desk r t
  change policyAct {s with installed := install h :: s.installed} (event k xs) = _
  rw [adding s h k xs rfl]
  change (bif k xs then Act.protect else policyAct (desk r t) (event k xs)) = _
  rw [before]
  cases e : eased xs with
  | true => rw [was xs e]; rfl
  | false => cases k xs <;> rfl

theorem byInstrument (m r t : Nat) (fuel : m ≤ r) (time : m ≤ t) :
    Wins true m field true instrument (desk r (t+2)) ∧
    Wins true m eased false instrument (desk r (t+2)) := by
  constructor
  · refine ⟨trivial, queued r t, rfl, trivial, verified r t, rfl, trivial, fitted r t, rfl,
      Or.inl rfl, readBack r t .protect, rfl, rfl, rfl, rfl, ?_, time, ?_⟩
    · change 5 + m ≤ r + 5
      omega
    · apply current
      intro xs e
      change (eased xs || _) = true
      rw [e]; rfl
  · refine ⟨trivial, queued r t, rfl, trivial, verified r t, rfl, trivial, fitted r t, rfl,
      Or.inl rfl, readBack r t .normalOp, rfl, rfl, rfl, rfl, ?_, time, ?_⟩
    · change 5 + m ≤ r + 5
      omega
    · exact current r t .normalOp eased (fun _ h => h)

theorem keepBill (r t : Nat) : Keeps checkBill (desk r t) := by
  refine ⟨Or.inl rfl, ?_⟩
  intro u h
  have e : u = bill r t true := Option.some.inj (h.symm.trans rfl)
  subst u
  refine ⟨Or.inl rfl, ?_⟩
  intro v g
  have e : v = settled r t true := Option.some.inj (g.symm.trans rfl)
  subst v
  exact Or.inr List.mem_cons_self

/-- Exact resource alternatives, over every finite adaptive experiment
    using the same requests as Diagnosis. r,t are increments above 46,24. -/
theorem price (d keep : Bool) (m r t : Nat) :
    Can d keep m r t ↔
      (m+3 ≤ r ∧ m ≤ t) ∨ (d = true ∧ keep = false ∧ m ≤ r ∧ m+2 ≤ t) := by
  refine ⟨lower, ?_⟩
  rintro (⟨f,g⟩ | ⟨h,drop,f,g⟩)
  · obtain ⟨yes,no⟩ := byBill d m r t f g
    exact ⟨checkBill,yes,no,fun _ => keepBill r t⟩
  · subst d keep
    obtain ⟨n,e⟩ : ∃ n, t = n + 2 := ⟨t-2, by omega⟩
    subst t
    obtain ⟨yes,no⟩ := byInstrument m r n f (by omega)
    exact ⟨instrument,yes,no,by simp⟩

/-- Immediate delivery permanently rules out diagnosis, even with direct
    sensors available for later installation and arbitrary extra reserves. -/
theorem tooLate (r t : Nat) (d : Bool) (m : Nat) :
    ¬ ∃ y p, execStep (desk r t) (.applyRevision true) = some y ∧
      Wins d m field true p y ∧ Wins d m eased false p y := by
  rintro ⟨y,p,deliver,a,b⟩
  obtain ⟨ops,z,xs,u,v,run,_,_,first,second,different,_⟩ :=
    firstSplit (keep := false) a b (by simp) (by simp)
  have same : Same z field eased := by
    apply hidden
    intro row diff k
    apply (reachable_preserves_phase_and_installed_mono (runOps_implies_reachable run)).2
    have hot : field row = true := by
      change (eased row || _) = true
      change (eased row || _) ≠ eased row at diff
      cases e : eased row <;> simp [e] at diff ⊢
      exact diff
    have ok := Diagnosis.decision 0 k row
    rw [hot] at ok
    have hit : AfterLoss.label (ready 0) (event k row) = true := by
      change (match AfterLoss.label (ready 0) (event k row) with
        | true => Act.protect | false => Act.normalOp) = .protect at ok
      cases e : AfterLoss.label (ready 0) (event k row) <;> simp [e] at ok ⊢
    have next : execStep (desk r t) (.applyRevision true) =
        some {ready 0 with reserve := r+8, stepsLeft := t+1} := rfl
    rw [next] at deliver
    cases Option.some.inj deliver
    exact hit
  have eq := same [.inr xs]
  simp only [List.map_cons, List.map_nil, resolve, runOps, first, second, Option.some.injEq] at eq
  exact different eq

#print axioms paid
#print axioms handover
#print axioms byBill
#print axioms byInstrument
#print axioms keepBill
#print axioms price
#print axioms tooLate

end Recheck
