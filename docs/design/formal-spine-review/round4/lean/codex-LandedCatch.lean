import Dao.Core.Persistence

open Dao.Core.Unfolding Dao.Core.Persistence Dao.Core.Arithmetic

namespace LandedCatch

inductive State where
  | fishing (breeders landed : Nat)
  | moored (breeders landed : Nat)

inductive Act where
  | haul | close | idle

open State Act

def recruits : Nat → Nat
  | 0 | 1 => 0
  | _+2 => 1

-- Each successful set lands one recruit produced by a spawning pair and loses one
-- breeder as bycatch. Closing loses one additional breeder and lands nothing.
-- The public season H bounds the number of sets. At sea a reachable stock is positive.
inductive Step (H : Nat) (ask : Nat → Bool) : State → Act → State → Prop where
  | land (r n : Nat) (season : n < H) (asked : ask n = true) :
      Step H ask (fishing (r+2) n) haul (fishing (r+1) (n+recruits (r+2)))
  | tieUp (r n : Nat) (reason : ask n = false ∨ H ≤ n ∨ r = 0) :
      Step H ask (fishing (r+1) n) close (moored r n)
  | rest (r n : Nat) : Step H ask (moored r n) idle (moored r n)

def fleet (H : Nat) (ask : Nat → Bool) : Process State Act := ⟨Step H ask⟩

def brood : State → Nat
  | fishing r _ | moored r _ => r

def catchCount : State → Nat
  | fishing _ n | moored _ n => n

def ledger : State → Nat
  | fishing r n => n+r
  | moored r n => n+(r+1)

def stopReason (H : Nat) (ask : Nat → Bool) : State → Prop
  | fishing _ _ => True
  | moored r n => ask n = false ∨ H ≤ n ∨ r = 0

def Healthy (x : State) := 2 ≤ brood x

theorem actualLanding {H : Nat} {ask : Nat → Bool} {s t : State} (h : Step H ask s haul t) :
    catchCount t = catchCount s + recruits (brood s) ∧ recruits (brood s) = 1 ∧
      brood t + 1 = brood s := by
  cases h
  exact ⟨rfl,rfl,rfl⟩

theorem healthyIffRecruiting (s : State) : Healthy s ↔ recruits (brood s) = 1 := by
  change 2 ≤ brood s ↔ recruits (brood s) = 1
  cases brood s with
  | zero => exact ⟨fun h => absurd h (Nat.not_succ_le_zero _), fun e => nomatch e⟩
  | succ n =>
    cases n with
    | zero => exact ⟨fun h => absurd h (Nat.not_succ_le_self 1), fun e => nomatch e⟩
    | succ k => exact ⟨fun _ => rfl, fun _ => Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))⟩

def audit (H B : Nat) (ask : Nat → Bool) (x : State) : Prop :=
  ledger x = B ∧ catchCount x ≤ H ∧ (∀ j, j < catchCount x → ask j = true) ∧ stopReason H ask x

theorem auditReach {H B : Nat} {ask : Nat → Bool} {x : State}
    (path : Reach (fleet H ask) (fishing B 0) x) : audit H B ask x := by
  have inv : Invariant (fleet H ask) (audit H B ask) := by
    intro s a t edge hs
    cases edge with
    | land r n season asked =>
      refine ⟨(Nat.succ_add n (r+1)).trans hs.1, season, ?_, True.intro⟩
      intro j hj
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
      | inl lt => exact hs.2.2.1 j lt
      | inr eq => exact eq.symm ▸ asked
    | tieUp _ _ reason => exact ⟨hs.1,hs.2.1,hs.2.2.1,reason⟩
    | rest _ _ => exact hs
  exact inv.reach path ⟨Nat.zero_add B, Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero j), True.intro⟩

-- The prefix is made out of genuine physical haul steps.
theorem haulPrefix (H : Nat) (ask : Nat → Bool) (k : Nat) :
    ∀ n r, n ≤ H → (∀ j, j < n → ask j = true) →
      k = n+(r+1) → Reach (fleet H ask) (fishing k 0) (fishing (r+1) n)
  | 0,r,_,_,eq => Eq.subst (motive := fun B => Reach (fleet H ask) (fishing B 0) (fishing (r+1) 0))
      (eq.trans (Nat.zero_add _)).symm (Reach.refl _ _)
  | n+1,r,season,go,eq =>
    have prior := haulPrefix H ask k n (r+1) (Nat.le_of_lt season)
      (fun j hj => go j (Nat.lt_succ_of_lt hj)) (eq.trans (Nat.succ_add n (r+1)))
    Reach.trans prior (Reach.ofStep (.land r n season (go n (Nat.lt_succ_self n)) : Step H ask _ _ _))

def SafeYield (H B : Nat) (ask : Nat → Bool) (k : Nat) : Prop :=
  (∃ r, Reach (fleet H ask) (fishing B 0) (moored r k)) ∧
  ViabilityKernel (fleet H ask) Healthy (fishing B 0)

theorem safeBound {H B k : Nat} {ask : Nat → Bool} (h : SafeYield H B ask k) :
    k ≤ H ∧ k+3 ≤ B := by
  obtain ⟨⟨r,path⟩,safe⟩ := h
  have log := auditReach path
  have stock : 2 ≤ r := safe _ path
  exact ⟨log.2.1,Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ stock) k) (Nat.le_of_eq log.1)⟩

theorem safeStop {H k r : Nat} {ask : Nat → Bool}
    (season : k ≤ H) (reserve : 2 ≤ r) (go : ∀ j, j < k → ask j = true)
    (stop : ask k = false ∨ H ≤ k) :
    SafeYield H (k+(r+1)) ask k := by
  have path := haulPrefix H ask (k+(r+1)) k r season go rfl
  have reason : ask k = false ∨ H ≤ k ∨ r=0 := stop.elim Or.inl (fun h => Or.inr (Or.inl h))
  refine ⟨⟨r,Reach.trans path (Reach.ofStep (.tieUp r k reason : Step H ask _ _ _))⟩,?_⟩
  intro x hx
  have log := auditReach hx
  have cap : catchCount x ≤ k := by
    cases stop with
    | inr h => exact Nat.le_trans log.2.1 h
    | inl h => exact Nat.le_of_not_gt fun lt =>
        Bool.noConfusion (h.symm.trans (log.2.2.1 k lt))
  have bound : catchCount x + 3 ≤ ledger x :=
    Nat.le_trans (Nat.add_le_add cap (Nat.succ_le_succ reserve)) (Nat.le_of_eq log.1.symm)
  cases x with
  | fishing s n => exact Nat.le_trans (Nat.le_succ 2) (leOfAddLeAddLeft bound)
  | moored s n => exact Nat.le_of_succ_le_succ (leOfAddLeAddLeft bound)

def BestSafe (H B k : Nat) : Prop :=
  (∃ ask, SafeYield H B ask k) ∧ ∀ ask j, SafeYield H B ask j → j ≤ k

def cutoff (k : Nat) (n : Nat) := if n < k then true else false

theorem bestSafeIff {H i k : Nat} (season : i ≤ H) :
    BestSafe H (i+3) k ↔ k=i := by
  have good : SafeYield H (i+3) (cutoff i) i :=
    safeStop season (Nat.le_refl 2) (fun j h => if_pos h) (.inl (if_neg (Nat.lt_irrefl i)))
  have upper : ∀ ask j, SafeYield H (i+3) ask j → j ≤ i :=
    fun _ _ h => leOfAddLeAddRight 3 (safeBound h).2
  constructor
  · intro ⟨⟨p,h⟩,best⟩
    exact Nat.le_antisymm (upper p k h) (best _ _ good)
  · intro eq
    subst k
    exact ⟨⟨_,good⟩,upper⟩

-- Before mooring every past control is a haul. The supplied record may carry
-- the complete public history. The same reader is used in both worlds.
def Both {O : Type} (record : Bool → Nat → O) (H a b : Nat) : Prop :=
  ∃ p : Nat → O → Bool, ∀ w : Bool,
    let i := if w then b else a
    ∃ k, SafeYield H (i+3) (fun n => p n (record w n)) k ∧ BestSafe H (i+3) k

theorem fisheryDeadline {O : Type} [DecidableEq O] (record : Bool → Nat → O)
    {H a b : Nat} (lt : a < b) (season : b ≤ H) :
    Both record H a b ↔ record false a ≠ record true a := by
  have room := Nat.le_trans (Nat.le_of_lt lt) season
  have pre := Nat.lt_of_lt_of_le lt season
  constructor
  · intro ⟨p,h⟩ eq
    obtain ⟨l,sl,bl⟩ := h false
    obtain ⟨u,su,bu⟩ := h true
    have el : l=a := (bestSafeIff room).mp bl
    have eu : u=b := (bestSafeIff season).mp bu
    subst l
    subst u
    obtain ⟨⟨r,path⟩,safe⟩ := sl
    obtain ⟨⟨_,highPath⟩,_⟩ := su
    have lowLog := auditReach path
    have highGo := (auditReach highPath).2.2.1 a lt
    have stays : 2 ≤ r := safe _ path
    have lowStop : p a (record false a) = false := by
      cases lowLog.2.2.2 with
      | inl h => exact h
      | inr h =>
        cases h with
        | inl late => exact absurd late (Nat.not_le_of_gt pre)
        | inr zero => exact absurd (zero ▸ stays : 2 ≤ 0) (Nat.not_succ_le_zero 1)
    exact Bool.noConfusion (lowStop.symm.trans ((congrArg (p a) eq).trans highGo))
  · intro diff
    let p : Nat → O → Bool := fun n o =>
      if n=a then (if o=record false a then false else true)
      else if n=b then false else true
    refine ⟨p, ?_⟩
    intro w
    cases w with
    | false =>
      refine ⟨a,safeStop room (Nat.le_refl 2) ?_ (.inl ((if_pos rfl).trans (if_pos rfl))),
        (bestSafeIff room).mpr rfl⟩
      intro n hn
      exact (if_neg (Nat.ne_of_lt hn)).trans (if_neg (Nat.ne_of_lt (Nat.lt_trans hn lt)))
    | true =>
      refine ⟨b,safeStop season (Nat.le_refl 2) ?_
        (.inl ((if_neg (Nat.ne_of_gt lt)).trans (if_pos rfl))), (bestSafeIff season).mpr rfl⟩
      intro n hn
      by_cases e : n=a
      · subst n
        exact (if_pos rfl).trans (if_neg (fun he => diff he.symm))
      · exact (if_neg e).trans (if_neg (Nat.ne_of_lt hn))

-- The public history before a decision consists of the actual observations of
-- successive fishing states. Every prior action at these prefixes was a haul.
def fishingLog {O : Type} (sensor : State → O) (B : Nat) : Nat → List O
  | 0 => [sensor (fishing B 0)]
  | n+1 => sensor (fishing (B-(n+1)) (n+1)) :: fishingLog sensor B n

theorem reconstructedStock {H B n r : Nat} {ask : Nat → Bool}
    (path : Reach (fleet H ask) (fishing B 0) (fishing r n)) : B-n = r :=
  (congrArg (fun z => z-n) (auditReach path).1.symm).trans (addSubCancelLeft n r)

def records {O : Type} (sensor : State → O) (a b : Nat) (w : Bool) :=
  fishingLog sensor ((if w then b else a)+3)

theorem catchHistoryDeadline {O : Type} [DecidableEq O] (sensor : State → O)
    {H a b : Nat} (lt : a < b) (season : b ≤ H) :
    Both (records sensor a b) H a b ↔
      fishingLog sensor (a+3) a ≠ fishingLog sensor (b+3) a :=
  fisheryDeadline _ lt season

def raw : Nat → Bool := fun _ => true

-- Unrestricted physical availability of an action, before applying a stopping rule.
def onMenu (H : Nat) (x : State) (act : Act) :=
  ∃ ask : Nat → Bool, Enabled (fleet H ask) x act

theorem haulOnMenu (H r n : Nat) :
    onMenu H (fishing r n) haul ↔ 2 ≤ r ∧ n < H := by
  constructor
  · intro ⟨_,_,edge⟩
    cases edge with
    | land s _ inSeason _ => exact ⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le s)),inSeason⟩
  · intro ⟨pair,inSeason⟩
    cases r with
    | zero => exact absurd pair (Nat.not_succ_le_zero _)
    | succ r =>
      cases r with
      | zero => exact absurd (Nat.le_of_succ_le_succ pair) (Nat.not_succ_le_zero _)
      | succ s => exact ⟨raw,_,.land s n inSeason rfl⟩

theorem closeOnMenu (H r n : Nat) :
    onMenu H (fishing r n) close ↔ 1 ≤ r := by
  constructor
  · intro ⟨_,_,edge⟩
    cases edge with
    | tieUp s _ _ => exact Nat.succ_le_succ (Nat.zero_le s)
  · intro pos
    cases r with
    | zero => exact absurd pos (Nat.not_succ_le_zero _)
    | succ s => exact ⟨fun _ => false,_,.tieUp s n (.inl rfl)⟩

-- Before mooring, these are all current public observations, even for a reader
-- told which controls are physically available. Idle only exists after mooring.
def catchAndMenu (H : Nat) : State → Nat × Bool × Bool
  | fishing r n => (n, if 2 ≤ r ∧ n < H then true else false, if 1 ≤ r then true else false)
  | moored _ n => (n,false,false)

theorem capActualCatch {H B : Nat} {ask : Nat → Bool} {s : State}
    (pos : 0 < B) (reach : Reach (fleet H ask) (fishing B 0) s) :
    catchCount s ≤ H ∧ catchCount s + 1 ≤ B := by
  have inv : Invariant (fleet H ask) (fun x => catchCount x + 1 ≤ ledger x) := by
    intro x _ y edge h
    cases edge with
    | land r n _ _ => exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le r)) (n+1)
    | tieUp r n _ => exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le r)) n
    | rest _ _ => exact h
  have start : catchCount (fishing B 0) + 1 ≤ ledger (fishing B 0) :=
    Nat.le_trans pos (Nat.le_of_eq (Nat.zero_add B).symm)
  have log := auditReach reach
  exact ⟨log.2.1,Nat.le_trans (inv.reach reach start) (Nat.le_of_eq log.1)⟩

def RawBest (H B : Nat) (ask : Nat → Bool) (k : Nat) : Prop :=
  (∃ r, Reach (fleet H ask) (fishing B 0) (moored r k)) ∧
  ∀ other s, Reach (fleet H other) (fishing B 0) s → catchCount s ≤ k

theorem smallRawFails :
    RawBest 4 4 raw 3 ∧ Reach (fleet 4 raw) (fishing 4 0) (fishing 1 3) ∧
    ¬ Healthy (fishing 1 3) := by
  have dip := haulPrefix 4 raw 4 3 0 (Nat.le_succ 3) (fun _ _ => rfl) rfl
  have park := Reach.trans dip (Reach.ofStep (.tieUp 0 3 (.inr (.inr rfl)) : Step 4 raw _ _ _))
  exact ⟨⟨⟨0,park⟩, fun _ _ hr => Nat.le_of_succ_le_succ
    ((capActualCatch (Nat.zero_lt_succ 3) hr).2)⟩,dip,Nat.not_succ_le_self 1⟩

theorem largeRawPersists :
    RawBest 4 7 raw 4 ∧ ViabilityKernel (fleet 4 raw) Healthy (fishing 7 0) := by
  have good : SafeYield 4 7 raw 4 :=
    safeStop (Nat.le_refl 4) (Nat.le_refl 2) (fun _ _ => rfl) (.inr (Nat.le_refl 4))
  exact ⟨⟨good.1,fun _ _ hr => (auditReach hr).2.1⟩,good.2⟩

theorem bothAtDecision :
    Reach (fleet 4 raw) (fishing 4 0) (fishing 3 1) ∧
    Reach (fleet 4 raw) (fishing 7 0) (fishing 6 1) ∧
    ViabilityKernel (fleet 4 raw) Healthy (fishing 6 1) ∧
    fishingLog (catchAndMenu 4) 4 1 = fishingLog (catchAndMenu 4) 7 1 := by
  have hl := haulPrefix 4 raw 4 1 2 (Nat.succ_le_succ (Nat.zero_le 3)) (fun _ _ => rfl) rfl
  have hh := haulPrefix 4 raw 7 1 5 (Nat.succ_le_succ (Nat.zero_le 3)) (fun _ _ => rfl) rfl
  exact ⟨hl,hh,fun y path => largeRawPersists.2 y (Reach.trans hh path),rfl⟩

theorem menuFirstSeparatesTooLate :
    fishingLog (catchAndMenu 4) 4 2 = fishingLog (catchAndMenu 4) 7 2 ∧
    fishingLog (catchAndMenu 4) 4 3 ≠ fishingLog (catchAndMenu 4) 7 3 ∧
    ¬ Both (records (catchAndMenu 4) 1 4) 4 1 4 := by
  refine ⟨rfl,?_,fun h => ((catchHistoryDeadline _ (Nat.succ_lt_succ (Nat.zero_lt_succ 2))
    (Nat.le_refl 4)).mp h) rfl⟩
  intro eq
  have bad : false = true := congrArg (fun (l : List (Nat × Bool × Bool)) =>
    match l with | (_,v,_)::_ => v | [] => true) eq
  exact Bool.noConfusion bad

theorem catchOnlyAtBreach :
    Reach (fleet 4 raw) (fishing 7 0) (fishing 4 3) ∧
    ViabilityKernel (fleet 4 raw) Healthy (fishing 4 3) ∧
    fishingLog catchCount 4 3 = fishingLog catchCount 7 3 := by
  have hh := haulPrefix 4 raw 7 3 3 (Nat.le_succ 3) (fun _ _ => rfl) rfl
  exact ⟨hh,fun y path => largeRawPersists.2 y (Reach.trans hh path),rfl⟩

-- Even the two admitted starts fail the endpoint lifting test under the raw rule.
theorem rawPairDoesNotLift :
    ¬ (∀ y, Reach (fleet 4 raw) (fishing 7 0) y →
      ∃ x, Reach (fleet 4 raw) (fishing 4 0) x ∧ catchCount x = catchCount y) := by
  intro lift
  obtain ⟨r,hr⟩ := largeRawPersists.1.1
  obtain ⟨x,hx,eq⟩ := lift _ hr
  have bound := (capActualCatch (Nat.zero_lt_succ 3) hx).2
  have bad : 5 ≤ 4 := Eq.subst (motive := fun n => n+1 ≤ 4) eq bound
  exact Nat.not_succ_le_self 4 bad

-- A single scheduled survey reports whether more than three breeders remain.
def surveyAt (d : Nat) (s : State) : Nat × Bool × Bool :=
  (catchCount s, Nat.beq (catchCount s) d,
    if catchCount s = d then Nat.blt 3 (brood s) else false)

theorem samplingDeadlineInstance :
    Both (records (surveyAt 1) 1 4) 4 1 4 ∧ ¬ Both (records (surveyAt 2) 1 4) 4 1 4 := by
  have lt : 1 < 4 := Nat.succ_lt_succ (Nat.zero_lt_succ 2)
  have distinct : fishingLog (surveyAt 1) 4 1 ≠ fishingLog (surveyAt 1) 7 1 := by
    intro eq
    have clash : false = true := congrArg (fun l : List (Nat × Bool × Bool) =>
      match l with | (_,_,v)::_ => v | [] => true) eq
    exact Bool.noConfusion clash
  exact ⟨(catchHistoryDeadline (surveyAt 1) lt (Nat.le_refl 4)).mpr distinct,
    fun h => (catchHistoryDeadline (surveyAt 2) lt (Nat.le_refl 4)).mp h rfl⟩

abbrev MenuLog := List (Nat × Bool × Bool)
def readerIn (B : Nat) (p : Nat → MenuLog → Bool) (n : Nat) :=
  p n (fishingLog (catchAndMenu 4) B n)

theorem safeReaderHighCap (p : Nat → MenuLog → Bool)
    (safe : ViabilityKernel (fleet 4 (readerIn 4 p)) Healthy (fishing 4 0))
    {y : State} (highPath : Reach (fleet 4 (readerIn 7 p)) (fishing 7 0) y) :
    catchCount y ≤ 1 := by
  apply Nat.le_of_not_gt
  intro used
  have highGo := (auditReach highPath).2.2.1
  have take0 : readerIn 4 p 0 = true := highGo 0 (Nat.lt_trans (Nat.zero_lt_succ 0) used)
  have take1 : readerIn 4 p 1 = true := highGo 1 used
  have go : ∀ j, j < 2 → readerIn 4 p j = true := by
    intro j hj
    cases j with
    | zero => exact take0
    | succ j =>
      cases j with
      | zero => exact take1
      | succ j => exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)) (Nat.not_lt_zero _)
  have late := haulPrefix 4 (readerIn 4 p) 4 2 1 (Nat.le_succ_of_le (Nat.le_succ 2)) go rfl
  cases e : readerIn 4 p 2 with
  | false =>
    have bad := Reach.trans late (Reach.ofStep (.tieUp 1 2 (.inl e) : Step 4 (readerIn 4 p) _ _ _))
    exact Nat.not_succ_le_self 1 (safe _ bad)
  | true =>
    have bad := Reach.trans late (Reach.ofStep (.land 0 2 (Nat.succ_lt_succ (Nat.succ_lt_succ
      (Nat.zero_lt_succ 1))) e : Step 4 (readerIn 4 p) _ _ _))
    exact Nat.not_succ_le_self 1 (safe _ bad)

theorem commonCapAttained : ∃ p : Nat → MenuLog → Bool,
    SafeYield 4 4 (readerIn 4 p) 1 ∧ SafeYield 4 7 (readerIn 7 p) 1 := by
  let p : Nat → MenuLog → Bool := fun n _ => cutoff 1 n
  have season : 1 ≤ 4 := Nat.succ_le_succ (Nat.zero_le 3)
  have left : SafeYield 4 4 (cutoff 1) 1 := safeStop season (Nat.le_refl 2)
    (fun _ h => if_pos h) (.inl (if_neg (Nat.lt_irrefl 1)))
  have right : SafeYield 4 7 (cutoff 1) 1 := safeStop (r := 5) season
    (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 3)))
    (fun _ h => if_pos h) (.inl (if_neg (Nat.lt_irrefl 1)))
  exact ⟨p,left,right⟩

#print axioms actualLanding
#print axioms healthyIffRecruiting
#print axioms auditReach
#print axioms haulPrefix
#print axioms safeBound
#print axioms safeStop
#print axioms bestSafeIff
#print axioms fisheryDeadline
#print axioms reconstructedStock
#print axioms catchHistoryDeadline
#print axioms haulOnMenu
#print axioms closeOnMenu
#print axioms capActualCatch
#print axioms smallRawFails
#print axioms largeRawPersists
#print axioms bothAtDecision
#print axioms menuFirstSeparatesTooLate
#print axioms catchOnlyAtBreach
#print axioms rawPairDoesNotLift
#print axioms samplingDeadlineInstance

#print axioms safeReaderHighCap
#print axioms commonCapAttained

end LandedCatch
