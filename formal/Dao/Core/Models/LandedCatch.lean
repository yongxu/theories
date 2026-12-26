import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unit

set_option genInjectivity false

/-!
# A Fishery Read Through Its Landed Catch

**Main theorem.** `seasonBodyInhabitedIff`: on the states reachable from the two admitted lakes, the unit body is inhabited over season `H` if and only if `H ≤ 1` or `H = 4`.

A finite model. A state holds a number of breeders and the cumulative landed catch, at sea or
moored. A haul needs two breeders and an open season `n < H`; it lands the one recruit they
produce and loses one breeder. Closing loses one breeder and lands nothing; after it the boat
idles. The guard `Healthy` is "at least two breeders", equivalently "a recruit is still produced".
The module proves: the best safe catch from `i + 3` breeders is exactly `i` (`bestSafeIff`); one
stopping rule that reads a public record attains the best safe catch in two lakes exactly when the
records differ at the smaller lake's last safe haul (`fisheryDeadline`, `catchHistoryDeadline`);
and, for lakes of `4` and `7` breeders with season `4`, the rule "haul whenever possible" maximises
the catch in each lake, ruins the small one and keeps the large one; the histories of catch and
available actions first differ at catch `3`, whereas one rule attains both best safe catches only
if the records differ at catch `1`, and a rule reading those histories that keeps the small lake
lands at most `1` in the large one (`smallRawFails`, `largeRawPersists`,
`menuFirstSeparatesTooLate`, `safeReaderHighCap`).

Read as a unit (`Dao.Core.Kernel.Unit`) with guard `Healthy`, its body is empty on the carrier of all
states, for every process and for the windows "catch" and "catch with the moored flag"
(`catchBodyEmpty`, `catchMooredBodyEmpty`). On the carrier of the states reachable from the two
admitted lakes it is exactly the set of states with catch `4`: the large lake once its season has
ended (`admittedBodyIff`). There the window is lossy, the guard is not constant, and of the three
inclusions of `JointKernel.fourLevels` only the first is strict (`admittedLevels`). Over every
season `H` the body there is inhabited exactly when `H ≤ 1` or `H = 4` (`seasonBodyInhabitedIff`).

The kernels used are the standard theory of knowledge and time over a transition system;
no new mathematics is claimed. The module does not say
that optimising a readable score must ruin what the score does not read: the season length, the
two lakes and the one-for-one cost are choices of this model. The reader in the deadline
statements is a function of the supplied record; the reader in `KnowsAlways` and in the body is
memoryless.
-/

namespace Dao.Core.Models.LandedCatch

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.JointKernel
open Dao.Core.Kernel.Unit

universe v w

/-! ## 1. The model -/

/-- Breeders and cumulative landed catch, at sea or moored. -/
inductive State where
  | fishing (breeders landed : Nat)
  | moored (breeders landed : Nat)

/-- Constructive injectivity for `State.fishing` (`#[]`, zero `propext`). -/
theorem State.fishingInj {b₁ l₁ b₂ l₂ : Nat}
    (h : State.fishing b₁ l₁ = State.fishing b₂ l₂) : b₁ = b₂ ∧ l₁ = l₂ :=
  ⟨congrArg (fun s => match s with | .fishing b _ => b | .moored b _ => b) h,
   congrArg (fun s => match s with | .fishing _ l => l | .moored _ l => l) h⟩

inductive Act where
  | haul | close | idle

open State Act

/-- Recruits produced by a stock: one if there are at least two breeders, none otherwise. -/
def recruits : Nat → Nat
  | 0 | 1 => 0
  | _+2 => 1

/-- Steps under season `H` and stopping rule `ask` (a function of the catch). A haul needs two
breeders, `n < H` and `ask n = true`; it lands the recruits and loses one breeder. Closing needs
one breeder and one of `ask n = false`, `H ≤ n`, or a single breeder; it loses one breeder. A
moored boat idles. -/
inductive Step (H : Nat) (ask : Nat → Bool) : State → Act → State → Prop where
  | land (r n : Nat) (season : n < H) (asked : ask n = true) :
      Step H ask (fishing (r+2) n) haul (fishing (r+1) (n+recruits (r+2)))
  | tieUp (r n : Nat) (reason : ask n = false ∨ H ≤ n ∨ r = 0) :
      Step H ask (fishing (r+1) n) close (moored r n)
  | rest (r n : Nat) : Step H ask (moored r n) idle (moored r n)

/-- The closed loop under season `H` and stopping rule `ask`. -/
def fleet (H : Nat) (ask : Nat → Bool) : Process State Act := ⟨Step H ask⟩

/-- The plant: a step is a step of the closed loop under some stopping rule. -/
def plant (H : Nat) : Process State Act := ⟨fun s a t => ∃ ask, Step H ask s a t⟩

def brood : State → Nat
  | fishing r _ | moored r _ => r

def catchCount : State → Nat
  | fishing _ n | moored _ n => n

/-- Catch plus breeders at sea; catch plus breeders plus one when moored. Constant along steps. -/
def ledger : State → Nat
  | fishing r n => n+r
  | moored r n => n+(r+1)

def stopReason (H : Nat) (ask : Nat → Bool) : State → Prop
  | fishing _ _ => True
  | moored r n => ask n = false ∨ H ≤ n ∨ r = 0

/-- At least two breeders. -/
def Healthy (x : State) := 2 ≤ brood x

/-- A haul lands exactly the recruits of the stock it starts from, that number is one, and one
breeder is lost. -/
theorem actualLanding {H : Nat} {ask : Nat → Bool} {s t : State} (h : Step H ask s haul t) :
    catchCount t = catchCount s + recruits (brood s) ∧ recruits (brood s) = 1 ∧
      brood t + 1 = brood s := by
  cases h
  exact ⟨rfl, rfl, rfl⟩

/-- `Healthy s` if and only if the stock of `s` produces a recruit. -/
theorem healthyIffRecruiting (s : State) : Healthy s ↔ recruits (brood s) = 1 := by
  change 2 ≤ brood s ↔ recruits (brood s) = 1
  cases brood s with
  | zero => exact ⟨fun h => absurd h (Nat.not_succ_le_zero _), fun e => nomatch e⟩
  | succ n =>
    cases n with
    | zero => exact ⟨fun h => absurd h (Nat.not_succ_le_self 1), fun e => nomatch e⟩
    | succ k => exact ⟨fun _ => rfl, fun _ => Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))⟩

/-! ## 2. Reachable states and the best safe catch -/

def audit (H B : Nat) (ask : Nat → Bool) (x : State) : Prop :=
  ledger x = B ∧ catchCount x ≤ H ∧ (∀ j, j < catchCount x → ask j = true) ∧ stopReason H ask x

/-- Every state reachable from `fishing B 0` under `fleet H ask` has ledger `B`, catch at most
`H`, was asked to haul at every earlier catch, and if moored has a reason to have closed. -/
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
    | tieUp _ _ reason => exact ⟨hs.1, hs.2.1, hs.2.2.1, reason⟩
    | rest _ _ => exact hs
  exact inv.reach path
    ⟨Nat.zero_add B, Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero j), True.intro⟩

/-- If `ask` says haul at every catch below `n ≤ H` and `k = n + (r + 1)`, then `fishing k 0`
reaches `fishing (r + 1) n` under `fleet H ask`. -/
theorem haulPrefix (H : Nat) (ask : Nat → Bool) (k : Nat) :
    ∀ n r, n ≤ H → (∀ j, j < n → ask j = true) →
      k = n+(r+1) → Reach (fleet H ask) (fishing k 0) (fishing (r+1) n)
  | 0, r, _, _, eq =>
    Eq.subst (motive := fun B => Reach (fleet H ask) (fishing B 0) (fishing (r+1) 0))
      (eq.trans (Nat.zero_add _)).symm (Reach.refl _ _)
  | n+1, r, season, go, eq =>
    have prior := haulPrefix H ask k n (r+1) (Nat.le_of_lt season)
      (fun j hj => go j (Nat.lt_succ_of_lt hj)) (eq.trans (Nat.succ_add n (r+1)))
    Reach.trans prior
      (Reach.ofStep (.land r n season (go n (Nat.lt_succ_self n)) : Step H ask _ _ _))

/-- From `B` breeders under `ask`, the boat can moor with catch `k`, and every reachable state is
`Healthy`. -/
def SafeYield (H B : Nat) (ask : Nat → Bool) (k : Nat) : Prop :=
  (∃ r, Reach (fleet H ask) (fishing B 0) (moored r k)) ∧
  ViabilityKernel (fleet H ask) Healthy (fishing B 0)

theorem safeBound {H B k : Nat} {ask : Nat → Bool} (h : SafeYield H B ask k) :
    k ≤ H ∧ k+3 ≤ B := by
  obtain ⟨⟨r, path⟩, safe⟩ := h
  have log := auditReach path
  have stock : 2 ≤ r := safe _ path
  exact ⟨log.2.1,
    Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ stock) k) (Nat.le_of_eq log.1)⟩

theorem safeStop {H k r : Nat} {ask : Nat → Bool}
    (season : k ≤ H) (reserve : 2 ≤ r) (go : ∀ j, j < k → ask j = true)
    (stop : ask k = false ∨ H ≤ k) :
    SafeYield H (k+(r+1)) ask k := by
  have path := haulPrefix H ask (k+(r+1)) k r season go rfl
  have reason : ask k = false ∨ H ≤ k ∨ r=0 := stop.elim Or.inl (fun h => Or.inr (Or.inl h))
  refine ⟨⟨r, Reach.trans path (Reach.ofStep (.tieUp r k reason : Step H ask _ _ _))⟩, ?_⟩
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

/-- `k` is a safe yield from `B` breeders under some rule, and no rule has a larger one. -/
def BestSafe (H B k : Nat) : Prop :=
  (∃ ask, SafeYield H B ask k) ∧ ∀ ask j, SafeYield H B ask j → j ≤ k

def cutoff (k : Nat) (n : Nat) := if n < k then true else false

/-- For `i ≤ H`, the best safe catch from `i + 3` breeders is `i`, and only `i`. -/
theorem bestSafeIff {H i k : Nat} (season : i ≤ H) :
    BestSafe H (i+3) k ↔ k=i := by
  have good : SafeYield H (i+3) (cutoff i) i :=
    safeStop season (Nat.le_refl 2) (fun j h => if_pos h) (.inl (if_neg (Nat.lt_irrefl i)))
  have upper : ∀ ask j, SafeYield H (i+3) ask j → j ≤ i :=
    fun _ _ h => leOfAddLeAddRight 3 (safeBound h).2
  constructor
  · intro ⟨⟨p, h⟩, best⟩
    exact Nat.le_antisymm (upper p k h) (best _ _ good)
  · intro eq
    subst k
    exact ⟨⟨_, good⟩, upper⟩

/-! ## 3. The deadline for a rule that reads a public record -/

/-- One rule `p`, reading the catch and the record of the world it is in, attains the best safe
catch both from `a + 3` breeders (world `false`) and from `b + 3` breeders (world `true`). -/
def Both {O : Type} (record : Bool → Nat → O) (H a b : Nat) : Prop :=
  ∃ p : Nat → O → Bool, ∀ w : Bool,
    let i := if w then b else a
    ∃ k, SafeYield H (i+3) (fun n => p n (record w n)) k ∧ BestSafe H (i+3) k

/-- For `a < b ≤ H` and records with decidable equality: one rule attains both best safe catches
if and only if the two records differ at catch `a`. -/
theorem fisheryDeadline {O : Type} [DecidableEq O] (record : Bool → Nat → O)
    {H a b : Nat} (lt : a < b) (season : b ≤ H) :
    Both record H a b ↔ record false a ≠ record true a := by
  have room := Nat.le_trans (Nat.le_of_lt lt) season
  have pre := Nat.lt_of_lt_of_le lt season
  constructor
  · intro ⟨p, h⟩ eq
    obtain ⟨l, sl, bl⟩ := h false
    obtain ⟨u, su, bu⟩ := h true
    have el : l=a := (bestSafeIff room).mp bl
    have eu : u=b := (bestSafeIff season).mp bu
    subst l
    subst u
    obtain ⟨⟨r, path⟩, safe⟩ := sl
    obtain ⟨⟨_, highPath⟩, _⟩ := su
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
      refine ⟨a, safeStop room (Nat.le_refl 2) ?_ (.inl ((if_pos rfl).trans (if_pos rfl))),
        (bestSafeIff room).mpr rfl⟩
      intro n hn
      exact (if_neg (Nat.ne_of_lt hn)).trans (if_neg (Nat.ne_of_lt (Nat.lt_trans hn lt)))
    | true =>
      refine ⟨b, safeStop season (Nat.le_refl 2) ?_
        (.inl ((if_neg (Nat.ne_of_gt lt)).trans (if_pos rfl))), (bestSafeIff season).mpr rfl⟩
      intro n hn
      by_cases e : n=a
      · subst n
        exact (if_pos rfl).trans (if_neg (fun he => diff he.symm))
      · exact (if_neg e).trans (if_neg (Nat.ne_of_lt hn))

/-- The readings of `sensor` at the states visited by `n` hauls from `B` breeders, latest
first. -/
def fishingLog {O : Type} (sensor : State → O) (B : Nat) : Nat → List O
  | 0 => [sensor (fishing B 0)]
  | n+1 => sensor (fishing (B-(n+1)) (n+1)) :: fishingLog sensor B n

theorem reconstructedStock {H B n r : Nat} {ask : Nat → Bool}
    (path : Reach (fleet H ask) (fishing B 0) (fishing r n)) : B-n = r :=
  (congrArg (fun z => z-n) (auditReach path).1.symm).trans (addSubCancelLeft n r)

def records {O : Type} (sensor : State → O) (a b : Nat) (w : Bool) :=
  fishingLog sensor ((if w then b else a)+3)

/-- `fisheryDeadline` for records that are sensor histories: one rule attains both best safe
catches if and only if the two histories differ at catch `a`. -/
theorem catchHistoryDeadline {O : Type} [DecidableEq O] (sensor : State → O)
    {H a b : Nat} (lt : a < b) (season : b ≤ H) :
    Both (records sensor a b) H a b ↔
      fishingLog sensor (a+3) a ≠ fishingLog sensor (b+3) a :=
  fisheryDeadline _ lt season

/-! ## 4. Lakes of `4` and `7` breeders, season `4` -/

/-- The rule that always asks for a haul. -/
def raw : Nat → Bool := fun _ => true

/-- `act` is a step of the plant from `x`. -/
def onMenu (H : Nat) (x : State) (act : Act) :=
  Enabled (plant H) x act

theorem haulOnMenu (H r n : Nat) :
    onMenu H (fishing r n) haul ↔ 2 ≤ r ∧ n < H := by
  constructor
  · intro ⟨_, _, edge⟩
    cases edge with
    | land s _ inSeason _ =>
      exact ⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le s)), inSeason⟩
  · intro ⟨pair, inSeason⟩
    cases r with
    | zero => exact absurd pair (Nat.not_succ_le_zero _)
    | succ r =>
      cases r with
      | zero => exact absurd (Nat.le_of_succ_le_succ pair) (Nat.not_succ_le_zero _)
      | succ s => exact ⟨_, raw, .land s n inSeason rfl⟩

theorem closeOnMenu (H r n : Nat) :
    onMenu H (fishing r n) close ↔ 1 ≤ r := by
  constructor
  · intro ⟨_, _, edge⟩
    cases edge with
    | tieUp s _ _ => exact Nat.succ_le_succ (Nat.zero_le s)
  · intro pos
    cases r with
    | zero => exact absurd pos (Nat.not_succ_le_zero _)
    | succ s => exact ⟨_, fun _ => false, .tieUp s n (.inl rfl)⟩

/-- The catch, whether a haul is on the menu, and whether closing is on the menu. -/
def catchAndMenu (H : Nat) : State → Nat × Bool × Bool
  | fishing r n => (n, if 2 ≤ r ∧ n < H then true else false, if 1 ≤ r then true else false)
  | moored _ n => (n, false, false)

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
  exact ⟨log.2.1, Nat.le_trans (inv.reach reach start) (Nat.le_of_eq log.1)⟩

/-- Under `ask` the boat can moor with catch `k` from `B` breeders, and no rule reaches a larger
catch. -/
def RawBest (H B : Nat) (ask : Nat → Bool) (k : Nat) : Prop :=
  (∃ r, Reach (fleet H ask) (fishing B 0) (moored r k)) ∧
  ∀ other s, Reach (fleet H other) (fishing B 0) s → catchCount s ≤ k

/-- From `4` breeders, season `4`: `raw` attains the largest reachable catch `3` and reaches a
state that is not `Healthy`. -/
theorem smallRawFails :
    RawBest 4 4 raw 3 ∧ Reach (fleet 4 raw) (fishing 4 0) (fishing 1 3) ∧
    ¬ Healthy (fishing 1 3) := by
  have dip := haulPrefix 4 raw 4 3 0 (Nat.le_succ 3) (fun _ _ => rfl) rfl
  have park := Reach.trans dip (Reach.ofStep (.tieUp 0 3 (.inr (.inr rfl)) : Step 4 raw _ _ _))
  exact ⟨⟨⟨0, park⟩, fun _ _ hr => Nat.le_of_succ_le_succ
    ((capActualCatch (Nat.zero_lt_succ 3) hr).2)⟩, dip, Nat.not_succ_le_self 1⟩

/-- From `7` breeders, season `4`: `raw` attains the largest reachable catch `4` and every
reachable state is `Healthy`. -/
theorem largeRawPersists :
    RawBest 4 7 raw 4 ∧ ViabilityKernel (fleet 4 raw) Healthy (fishing 7 0) := by
  have good : SafeYield 4 7 raw 4 :=
    safeStop (Nat.le_refl 4) (Nat.le_refl 2) (fun _ _ => rfl) (.inr (Nat.le_refl 4))
  exact ⟨⟨good.1, fun _ _ hr => (auditReach hr).2.1⟩, good.2⟩

/-- After one haul the two lakes have the same history of catch and menu, and the large lake is
in the invariance kernel of `Healthy` under `raw`. -/
theorem bothAtDecision :
    Reach (fleet 4 raw) (fishing 4 0) (fishing 3 1) ∧
    Reach (fleet 4 raw) (fishing 7 0) (fishing 6 1) ∧
    ViabilityKernel (fleet 4 raw) Healthy (fishing 6 1) ∧
    fishingLog (catchAndMenu 4) 4 1 = fishingLog (catchAndMenu 4) 7 1 := by
  have hl := haulPrefix 4 raw 4 1 2 (Nat.succ_le_succ (Nat.zero_le 3)) (fun _ _ => rfl) rfl
  have hh := haulPrefix 4 raw 7 1 5 (Nat.succ_le_succ (Nat.zero_le 3)) (fun _ _ => rfl) rfl
  exact ⟨hl, hh, fun y path => largeRawPersists.2 y (Reach.trans hh path), rfl⟩

/-- The histories of catch and menu agree after two hauls and differ after three, and no rule
reading them attains both best safe catches. -/
theorem menuFirstSeparatesTooLate :
    fishingLog (catchAndMenu 4) 4 2 = fishingLog (catchAndMenu 4) 7 2 ∧
    fishingLog (catchAndMenu 4) 4 3 ≠ fishingLog (catchAndMenu 4) 7 3 ∧
    ¬ Both (records (catchAndMenu 4) 1 4) 4 1 4 := by
  refine ⟨rfl, ?_, fun h => ((catchHistoryDeadline _ (Nat.succ_lt_succ (Nat.zero_lt_succ 2))
    (Nat.le_refl 4)).mp h) rfl⟩
  intro eq
  have bad : false = true := congrArg (fun (l : List (Nat × Bool × Bool)) =>
    match l with | (_, v, _)::_ => v | [] => true) eq
  exact Bool.noConfusion bad

/-- The catch histories of the two lakes agree after three hauls, where the large lake is still
in the invariance kernel of `Healthy` under `raw`. -/
theorem catchOnlyAtBreach :
    Reach (fleet 4 raw) (fishing 7 0) (fishing 4 3) ∧
    ViabilityKernel (fleet 4 raw) Healthy (fishing 4 3) ∧
    fishingLog catchCount 4 3 = fishingLog catchCount 7 3 := by
  have hh := haulPrefix 4 raw 7 3 3 (Nat.le_succ 3) (fun _ _ => rfl) rfl
  exact ⟨hh, fun y path => largeRawPersists.2 y (Reach.trans hh path), rfl⟩

/-- Under `raw`, the large lake reaches a catch that the small lake does not reach. -/
theorem rawPairDoesNotLift :
    ¬ (∀ y, Reach (fleet 4 raw) (fishing 7 0) y →
      ∃ x, Reach (fleet 4 raw) (fishing 4 0) x ∧ catchCount x = catchCount y) := by
  intro lift
  obtain ⟨r, hr⟩ := largeRawPersists.1.1
  obtain ⟨x, hx, eq⟩ := lift _ hr
  have bound := (capActualCatch (Nat.zero_lt_succ 3) hx).2
  have bad : 5 ≤ 4 := Eq.subst (motive := fun n => n+1 ≤ 4) eq bound
  exact Nat.not_succ_le_self 4 bad

/-- The catch, whether the catch is `d`, and at catch `d` whether more than three breeders
remain. -/
def surveyAt (d : Nat) (s : State) : Nat × Bool × Bool :=
  (catchCount s, Nat.beq (catchCount s) d,
    if catchCount s = d then Nat.blt 3 (brood s) else false)

/-- A survey at catch `1` lets one rule attain both best safe catches; a survey at catch `2`
does not. -/
theorem samplingDeadlineInstance :
    Both (records (surveyAt 1) 1 4) 4 1 4 ∧ ¬ Both (records (surveyAt 2) 1 4) 4 1 4 := by
  have lt : 1 < 4 := Nat.succ_lt_succ (Nat.zero_lt_succ 2)
  have distinct : fishingLog (surveyAt 1) 4 1 ≠ fishingLog (surveyAt 1) 7 1 := by
    intro eq
    have clash : false = true := congrArg (fun l : List (Nat × Bool × Bool) =>
      match l with | (_, _, v)::_ => v | [] => true) eq
    exact Bool.noConfusion clash
  exact ⟨(catchHistoryDeadline (surveyAt 1) lt (Nat.le_refl 4)).mpr distinct,
    fun h => (catchHistoryDeadline (surveyAt 2) lt (Nat.le_refl 4)).mp h rfl⟩

abbrev MenuLog := List (Nat × Bool × Bool)

def readerIn (B : Nat) (p : Nat → MenuLog → Bool) (n : Nat) :=
  p n (fishingLog (catchAndMenu 4) B n)

/-- A rule reading the history of catch and menu that keeps the small lake `Healthy` reaches
catch at most `1` in the large lake. -/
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
      | succ j =>
        exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)) (Nat.not_lt_zero _)
  have late := haulPrefix 4 (readerIn 4 p) 4 2 1 (Nat.le_succ_of_le (Nat.le_succ 2)) go rfl
  cases e : readerIn 4 p 2 with
  | false =>
    have bad := Reach.trans late
      (Reach.ofStep (.tieUp 1 2 (.inl e) : Step 4 (readerIn 4 p) _ _ _))
    exact Nat.not_succ_le_self 1 (safe _ bad)
  | true =>
    have bad := Reach.trans late
      (Reach.ofStep (.land 0 2 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))) e :
        Step 4 (readerIn 4 p) _ _ _))
    exact Nat.not_succ_le_self 1 (safe _ bad)

/-- Some rule reading the history of catch and menu has safe yield `1` in both lakes. -/
theorem commonCapAttained : ∃ p : Nat → MenuLog → Bool,
    SafeYield 4 4 (readerIn 4 p) 1 ∧ SafeYield 4 7 (readerIn 7 p) 1 := by
  let p : Nat → MenuLog → Bool := fun n _ => cutoff 1 n
  have season : 1 ≤ 4 := Nat.succ_le_succ (Nat.zero_le 3)
  have left : SafeYield 4 4 (cutoff 1) 1 := safeStop season (Nat.le_refl 2)
    (fun _ h => if_pos h) (.inl (if_neg (Nat.lt_irrefl 1)))
  have right : SafeYield 4 7 (cutoff 1) 1 := safeStop (r := 5) season
    (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 3)))
    (fun _ h => if_pos h) (.inl (if_neg (Nat.lt_irrefl 1)))
  exact ⟨p, left, right⟩

/-! ## 5. The body on the carrier of all states -/

def isMoored : State → Bool
  | fishing _ _ => false
  | moored _ _ => true

/-- The same position and catch with no breeders. -/
def strip : State → State
  | fishing _ n => fishing 0 n
  | moored _ n => moored 0 n

theorem stripNotHealthy (s : State) : ¬ Healthy (strip s) := by
  cases s
  · exact Nat.not_succ_le_zero 1
  · exact Nat.not_succ_le_zero 1

/-- For every process `P` on all states and every window that does not separate a state from its
`strip`, the unit with guard `Healthy` has an empty body. -/
theorem bodyEmptyOfStrip {A : Type v} {O : Type w} (P : Process State A) (q : State → O)
    (hq : ∀ s, q s = q (strip s)) (s : State) :
    ¬ (Triple.mk P q Healthy).body s :=
  fun h =>
    have j : (withJumps P q).step s none (strip s) := hq s
    stripNotHealthy s (h (strip s) (Reach.ofStep j)).1

/-- On all states, for every process, the unit with window "catch" and guard `Healthy` has an
empty body. -/
theorem catchBodyEmpty {A : Type v} (P : Process State A) (s : State) :
    ¬ (Triple.mk P catchCount Healthy).body s :=
  bodyEmptyOfStrip P catchCount
    (fun s => match s with
      | fishing _ _ => rfl
      | moored _ _ => rfl) s

/-- On all states, for every process, the unit with window "catch and moored flag" and guard
`Healthy` has an empty body. -/
theorem catchMooredBodyEmpty {A : Type v} (P : Process State A) (s : State) :
    ¬ (Triple.mk P (fun x => (catchCount x, isMoored x)) Healthy).body s :=
  bodyEmptyOfStrip P (fun x => (catchCount x, isMoored x))
    (fun s => match s with
      | fishing _ _ => rfl
      | moored _ _ => rfl) s

/-! ## 6. The body on the states reachable from the two admitted lakes -/

/-- Every state reachable from `fishing B 0` in the plant has ledger `B`, catch at most `H`, and
catch below its ledger. -/
theorem plantAudit {H B : Nat} {x : State} (pos : 0 < B)
    (path : Reach (plant H) (fishing B 0) x) :
    ledger x = B ∧ catchCount x ≤ H ∧ catchCount x + 1 ≤ ledger x := by
  have inv : Invariant (plant H)
      (fun x => ledger x = B ∧ catchCount x ≤ H ∧ catchCount x + 1 ≤ ledger x) := by
    intro s a t hStep hs
    have hSome : ∃ ask, Step H ask s a t := hStep
    obtain ⟨ask, edge⟩ := hSome
    cases edge with
    | land r n season asked =>
      exact ⟨(Nat.succ_add n (r+1)).trans hs.1, season,
        Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le r)) (n+1)⟩
    | tieUp r n reason => exact hs
    | rest r n => exact hs
  exact inv.reach path
    ⟨Nat.zero_add B, Nat.zero_le H, Nat.le_trans pos (Nat.le_of_eq (Nat.zero_add B).symm)⟩

/-- `P` has every step of the closed loop under `raw` and only steps of the plant, season `H`. At
season `4` this is `Between` by definition. -/
def BetweenAt (H : Nat) (P : Process State Act) : Prop :=
  (∀ s a t, (fleet H raw).step s a t → P.step s a t) ∧
  (∀ s a t, P.step s a t → (plant H).step s a t)

/-- `P` has every step of the closed loop under `raw` and only steps of the plant, season `4`. -/
def Between (P : Process State Act) : Prop :=
  (∀ s a t, (fleet 4 raw).step s a t → P.step s a t) ∧
  (∀ s a t, P.step s a t → (plant 4).step s a t)

theorem betweenRaw : Between (fleet 4 raw) :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => ⟨raw, h⟩⟩

theorem betweenPlant : Between (plant 4) :=
  ⟨fun _ _ _ h => ⟨raw, h⟩, fun _ _ _ h => h⟩

/-- Reachable under `P` from the lake of `4` breeders or from the lake of `7`. -/
def Admitted (P : Process State Act) (x : State) : Prop :=
  Reach P (fishing 4 0) x ∨ Reach P (fishing 7 0) x

theorem Admitted.step {P : Process State Act} {x y : State} {a : Act}
    (h : Admitted P x) (st : P.step x a y) : Admitted P y :=
  h.elim (fun r => Or.inl (Reach.trans r (Reach.ofStep st)))
    (fun r => Or.inr (Reach.trans r (Reach.ofStep st)))

/-- `P` restricted to the admitted states. -/
def onAdmitted (P : Process State Act) : Process {x : State // Admitted P x} Act :=
  ⟨fun x a y => P.step x.1 a y.1⟩

/-- The unit on the admitted states: process `P`, window "catch", guard `Healthy`. -/
def admittedUnit (P : Process State Act) : Triple {x : State // Admitted P x} Act Nat :=
  ⟨onAdmitted P, fun x => catchCount x.1, fun x => Healthy x.1⟩

/-- A state admitted under a process between the closed loop and the plant at season `H` is
admitted under the plant. -/
theorem admittedPlantAt {H : Nat} {P : Process State Act} (h : BetweenAt H P) {x : State}
    (hx : Admitted P x) : Admitted (plant H) x :=
  hx.elim (fun r => Or.inl (Reach.map (f := fun a => a) h.2 r))
    (fun r => Or.inr (Reach.map (f := fun a => a) h.2 r))

/-- Every state admitted under the plant at season `H` has catch at most `H` and at most `6`. -/
theorem admittedCatchBound {H : Nat} {x : State} (hx : Admitted (plant H) x) :
    catchCount x ≤ H ∧ catchCount x ≤ 6 :=
  hx.elim
    (fun r =>
      have log := plantAudit (Nat.zero_lt_succ 3) r
      ⟨log.2.1, Nat.le_of_succ_le_succ (Nat.le_trans log.2.2
        (Nat.le_trans (Nat.le_of_eq log.1) (Nat.le_add_left 4 3)))⟩)
    (fun r =>
      have log := plantAudit (Nat.zero_lt_succ 6) r
      ⟨log.2.1, Nat.le_of_succ_le_succ (Nat.le_trans log.2.2 (Nat.le_of_eq log.1))⟩)

/-- At every season `H`: an admitted state whose catch plus three is at most its ledger is
`Healthy` and has a step of `P` to an admitted state. -/
theorem liveOfReserveAt {H : Nat} {P : Process State Act} (h : BetweenAt H P) (s : State)
    (hs : Admitted P s) (bound : catchCount s + 3 ≤ ledger s) :
    (admittedUnit P).liveGuard ⟨s, hs⟩ := by
  cases s with
  | fishing r n =>
    have hr : 3 ≤ r := leOfAddLeAddLeft bound
    cases r with
    | zero => exact absurd hr (Nat.not_succ_le_zero 2)
    | succ r₁ =>
      cases r₁ with
      | zero => exact absurd (Nat.le_of_succ_le_succ hr) (Nat.not_succ_le_zero 1)
      | succ r₂ =>
        cases Nat.lt_or_ge n H with
        | inl lt =>
          have st : P.step (fishing (r₂+2) n) haul (fishing (r₂+1) (n+1)) :=
            h.1 _ _ _ (Step.land r₂ n lt rfl :
              Step H raw (fishing (r₂+2) n) haul (fishing (r₂+1) (n+1)))
          exact ⟨Nat.le_add_left 2 r₂, haul, ⟨fishing (r₂+1) (n+1), hs.step st⟩, st⟩
        | inr ge =>
          have st : P.step (fishing (r₂+2) n) close (moored (r₂+1) n) :=
            h.1 _ _ _ (Step.tieUp (r₂+1) n (Or.inr (Or.inl ge)) :
              Step H raw (fishing (r₂+2) n) close (moored (r₂+1) n))
          exact ⟨Nat.le_add_left 2 r₂, close, ⟨moored (r₂+1) n, hs.step st⟩, st⟩
  | moored r n =>
    have hr : 3 ≤ r + 1 := leOfAddLeAddLeft bound
    have st : P.step (moored r n) idle (moored r n) :=
      h.1 _ _ _ (Step.rest r n : Step H raw (moored r n) idle (moored r n))
    exact ⟨Nat.le_of_succ_le_succ hr, idle, ⟨moored r n, hs⟩, st⟩

theorem admittedPlant {P : Process State Act} (h : Between P) {x : State}
    (hx : Admitted P x) : Admitted (plant 4) x :=
  admittedPlantAt h hx

theorem admittedCatchLe {x : State} (hx : Admitted (plant 4) x) : catchCount x ≤ 4 :=
  (admittedCatchBound hx).1

theorem admittedSeasonEnd {x : State} (hx : Admitted (plant 4) x) (hc : catchCount x = 4) :
    catchCount x + 3 ≤ ledger x :=
  hx.elim
    (fun r => False.elim (Nat.not_succ_le_self 4
      (Eq.subst (motive := fun k => k + 1 ≤ 4) hc
        (Eq.subst (motive := fun k => catchCount x + 1 ≤ k)
          (plantAudit (Nat.zero_lt_succ 3) r).1 (plantAudit (Nat.zero_lt_succ 3) r).2.2))))
    (fun r => Eq.subst (motive := fun k => catchCount x + 3 ≤ k)
      (plantAudit (Nat.zero_lt_succ 6) r).1.symm
      (Eq.subst (motive := fun k => k + 3 ≤ 7) hc.symm (Nat.le_refl 7)))

set_option linter.unusedVariables false in
/-- An admitted state with catch at most `4` and catch plus three at most its ledger is `Healthy`
and has a step of `P` to an admitted state. The bound `le` is not needed: this is
`liveOfReserveAt` at season `4`. -/
theorem liveOfReserve {P : Process State Act} (h : Between P) (s : State) (hs : Admitted P s)
    (le : catchCount s ≤ 4) (bound : catchCount s + 3 ≤ ledger s) :
    (admittedUnit P).liveGuard ⟨s, hs⟩ :=
  liveOfReserveAt h s hs bound

theorem seasonEndClosed {P : Process State Act} (h : Between P) {s t : State} {a : Act}
    (st : P.step s a t) (hc : catchCount s = 4) : catchCount t = 4 := by
  have hSome : ∃ ask, Step 4 ask s a t := h.2 s a t st
  obtain ⟨ask, edge⟩ := hSome
  cases edge with
  | land r n season asked =>
    have hn : n = 4 := hc
    exact absurd (Eq.subst (motive := fun k => k < 4) hn season) (Nat.lt_irrefl 4)
  | tieUp r n reason => exact hc
  | rest r n => exact hc

/-- An admitted state with catch `4` is in the body. -/
theorem seasonEndInBody {P : Process State Act} (h : Between P)
    (x : {x : State // Admitted P x}) (hc : catchCount x.1 = 4) : (admittedUnit P).body x :=
  (admittedUnit P).bodyLargest (K := fun y => catchCount y.1 = 4)
    ⟨fun y hy => liveOfReserve h y.1 y.2 (Nat.le_of_eq hy)
        (admittedSeasonEnd (admittedPlant h y.2) hy),
     fun y _ z st hy => seasonEndClosed h (s := y.1) (t := z.1) st hy⟩
    (fun _ hy _ e => e.symm.trans hy) x hc

/-- The first three hauls of the small lake are steps of `P`. -/
theorem thinPath {P : Process State Act} (h : Between P) :
    P.step (fishing 4 0) haul (fishing 3 1) ∧ P.step (fishing 3 1) haul (fishing 2 2) ∧
      P.step (fishing 2 2) haul (fishing 1 3) :=
  ⟨h.1 _ _ _ (Step.land 2 0 (Nat.zero_lt_succ 3) rfl :
      Step 4 raw (fishing 4 0) haul (fishing 3 1)),
   h.1 _ _ _ (Step.land 1 1 (Nat.succ_lt_succ (Nat.zero_lt_succ 2)) rfl :
      Step 4 raw (fishing 3 1) haul (fishing 2 2)),
   h.1 _ _ _ (Step.land 0 2 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))) rfl :
      Step 4 raw (fishing 2 2) haul (fishing 1 3))⟩

theorem thinAdmitted {P : Process State Act} (h : Between P) :
    Admitted P (fishing 4 0) ∧ Admitted P (fishing 3 1) ∧ Admitted P (fishing 2 2) ∧
      Admitted P (fishing 1 3) :=
  have a0 : Admitted P (fishing 4 0) := Or.inl (Reach.refl P _)
  have a1 : Admitted P (fishing 3 1) := a0.step (thinPath h).1
  have a2 : Admitted P (fishing 2 2) := a1.step (thinPath h).2.1
  have a3 : Admitted P (fishing 1 3) := a2.step (thinPath h).2.2
  ⟨a0, a1, a2, a3⟩

/-- For each catch `n < 4` some admitted state with catch `n` reaches, inside the admitted
states, a state that is not `Healthy`. -/
theorem belowSeasonBreach {P : Process State Act} (h : Between P) : ∀ n, n < 4 →
    ∃ t : {x : State // Admitted P x}, catchCount t.1 = n ∧
      ∃ z : {x : State // Admitted P x}, Reach (onAdmitted P) t z ∧ ¬ Healthy z.1 := by
  have adm := thinAdmitted h
  have path := thinPath h
  have e01 : (onAdmitted P).step ⟨fishing 4 0, adm.1⟩ haul ⟨fishing 3 1, adm.2.1⟩ := path.1
  have e12 : (onAdmitted P).step ⟨fishing 3 1, adm.2.1⟩ haul ⟨fishing 2 2, adm.2.2.1⟩ :=
    path.2.1
  have e23 : (onAdmitted P).step ⟨fishing 2 2, adm.2.2.1⟩ haul ⟨fishing 1 3, adm.2.2.2⟩ :=
    path.2.2
  have bad : ¬ Healthy (fishing 1 3) := Nat.not_succ_le_self 1
  intro n hn
  cases n with
  | zero =>
    exact ⟨⟨fishing 4 0, adm.1⟩, rfl, ⟨fishing 1 3, adm.2.2.2⟩,
      Reach.trans (Reach.ofStep e01) (Reach.trans (Reach.ofStep e12) (Reach.ofStep e23)), bad⟩
  | succ n =>
    cases n with
    | zero =>
      exact ⟨⟨fishing 3 1, adm.2.1⟩, rfl, ⟨fishing 1 3, adm.2.2.2⟩,
        Reach.trans (Reach.ofStep e12) (Reach.ofStep e23), bad⟩
    | succ n =>
      cases n with
      | zero =>
        exact ⟨⟨fishing 2 2, adm.2.2.1⟩, rfl, ⟨fishing 1 3, adm.2.2.2⟩, Reach.ofStep e23, bad⟩
      | succ n =>
        cases n with
        | zero =>
          exact ⟨⟨fishing 1 3, adm.2.2.2⟩, rfl, ⟨fishing 1 3, adm.2.2.2⟩,
            Reach.refl (onAdmitted P) _, bad⟩
        | succ n => exact absurd hn (Nat.not_lt_of_ge (Nat.le_add_left 4 n))

/-- An admitted state at which `KnowsAlways` holds for the live guard has catch `4`. -/
theorem knowsOnlyAtSeasonEnd {P : Process State Act} (h : Between P)
    (x : {x : State // Admitted P x})
    (hk : KnowsAlways (admittedUnit P).proc (admittedUnit P).window
      (admittedUnit P).liveGuard x) : catchCount x.1 = 4 :=
  (Nat.lt_or_eq_of_le (admittedCatchLe (admittedPlant h x.2))).elim
    (fun lt =>
      match belowSeasonBreach h (catchCount x.1) lt with
      | ⟨t, ht, z, hr, bad⟩ => False.elim (bad (hk t ht.symm z hr).1))
    id

/-- On the states reachable from the lakes of `4` and `7` breeders, for every `P` between the
closed loop under `raw` and the plant: a state is in the body if and only if its catch is `4`. -/
theorem admittedBodyIff {P : Process State Act} (h : Between P)
    (x : {x : State // Admitted P x}) : (admittedUnit P).body x ↔ catchCount x.1 = 4 :=
  ⟨fun hb =>
     have lv := fourLevels (admittedUnit P).proc (admittedUnit P).window
       (admittedUnit P).liveGuard x
     knowsOnlyAtSeasonEnd h x (lv.2.1 (lv.1 hb)),
   seasonEndInBody h x⟩

theorem thickEndAdmitted {P : Process State Act} (h : Between P) : Admitted P (moored 2 4) :=
  have sail : Reach (fleet 4 raw) (fishing 7 0) (fishing 3 4) :=
    haulPrefix 4 raw 7 4 2 (Nat.le_refl 4) (fun _ _ => rfl) rfl
  have park : Reach (fleet 4 raw) (fishing 3 4) (moored 2 4) :=
    Reach.ofStep (Step.tieUp 2 4 (Or.inr (Or.inl (Nat.le_refl 4))) :
      Step 4 raw (fishing 3 4) close (moored 2 4))
  Or.inr (Reach.map (f := fun a => a) h.1 (Reach.trans sail park))

/-- The unit on the admitted states with the moored large lake at the end of its season as
seed. -/
def seasonEndCore {P : Process State Act} (h : Between P) :
    ZiCore {x : State // Admitted P x} Act Nat where
  toTriple := admittedUnit P
  seed := ⟨moored 2 4, thickEndAdmitted h⟩
  alive := seasonEndInBody h ⟨moored 2 4, thickEndAdmitted h⟩ rfl

/-- The window is lossy: the two admitted starts are distinct states with the same reading. -/
theorem admittedWindowLossy (P : Process State Act) :
    ∃ x y : {x : State // Admitted P x},
      x.1 ≠ y.1 ∧ (admittedUnit P).window x = (admittedUnit P).window y :=
  ⟨⟨fishing 4 0, Or.inl (Reach.refl P _)⟩, ⟨fishing 7 0, Or.inr (Reach.refl P _)⟩,
   fun e => Nat.ne_of_lt (show (4 : Nat) < 7 from Nat.le_add_right 5 2) (congrArg brood e),
   rfl⟩

/-- The guard is not constant on the admitted states. -/
theorem admittedGuardNotConstant {P : Process State Act} (h : Between P) :
    ∃ x y : {x : State // Admitted P x},
      (admittedUnit P).guard x ∧ ¬ (admittedUnit P).guard y :=
  ⟨⟨fishing 7 0, Or.inr (Reach.refl P _)⟩, ⟨fishing 1 3, (thinAdmitted h).2.2.2⟩,
   Nat.le_add_right 2 5, Nat.not_succ_le_self 1⟩

/-- The body is inhabited. -/
theorem admittedBodyInhabited {P : Process State Act} (h : Between P) :
    ∃ x, (admittedUnit P).body x :=
  ⟨(seasonEndCore h).seed, (seasonEndCore h).alive⟩

/-- The large lake's start is in the invariance kernel of the live guard. -/
theorem thickStartLive {P : Process State Act} (h : Between P) :
    ViabilityKernel (admittedUnit P).proc (admittedUnit P).liveGuard
      ⟨fishing 7 0, Or.inr (Reach.refl P _)⟩ :=
  fun y hr =>
    have r : Reach (plant 4) (fishing 7 0) y.1 :=
      Reach.map (f := Subtype.val) (fun s a t st => h.2 s.1 a t.1 st) hr
    have log := plantAudit (Nat.zero_lt_succ 6) r
    liveOfReserve h y.1 y.2 log.2.1
      (Nat.le_trans (Nat.add_le_add_right log.2.1 3) (Nat.le_of_eq log.1.symm))

/-- Where the unit sits in `JointKernel.fourLevels` for its live guard: some state is in the
invariance kernel and not in `KnowsAlways`, and `KnowsAlways` lies in the body, so the other two
inclusions are equalities. -/
theorem admittedLevels {P : Process State Act} (h : Between P) :
    (∃ x, ViabilityKernel (admittedUnit P).proc (admittedUnit P).liveGuard x ∧
      ¬ KnowsAlways (admittedUnit P).proc (admittedUnit P).window
        (admittedUnit P).liveGuard x) ∧
    (∀ x, KnowsAlways (admittedUnit P).proc (admittedUnit P).window
        (admittedUnit P).liveGuard x → (admittedUnit P).body x) :=
  ⟨⟨⟨fishing 7 0, Or.inr (Reach.refl P _)⟩, thickStartLive h,
     fun hk => Nat.ne_of_lt (Nat.zero_lt_succ 3) (knowsOnlyAtSeasonEnd h _ hk)⟩,
   fun x hk => seasonEndInBody h x (knowsOnlyAtSeasonEnd h x hk)⟩

/-- The unit is not `AsWhole`: at catch `3` the large lake can haul and the small lake cannot. -/
theorem admittedNotAsWhole {P : Process State Act} (h : Between P) :
    ¬ (admittedUnit P).AsWhole := by
  intro lift
  have thick : Reach (fleet 4 raw) (fishing 7 0) (fishing 4 3) :=
    haulPrefix 4 raw 7 3 3 (Nat.le_succ 3) (fun _ _ => rfl) rfl
  have a43 : Admitted P (fishing 4 3) := Or.inr (Reach.map (f := fun a => a) h.1 thick)
  have st : P.step (fishing 4 3) haul (fishing 3 4) :=
    h.1 _ _ _ (Step.land 2 3 (Nat.lt_succ_self 3) rfl :
      Step 4 raw (fishing 4 3) haul (fishing 3 4))
  have lifted := lift ⟨fishing 1 3, (thinAdmitted h).2.2.2⟩ ⟨fishing 4 3, a43⟩ rfl haul
    ⟨fishing 3 4, a43.step st⟩ st
  obtain ⟨s', hs', _⟩ := lifted
  have hSome : ∃ ask, Step 4 ask (fishing 1 3) haul s'.1 := h.2 _ _ _ hs'
  obtain ⟨ask, edge⟩ := hSome
  exact Nat.not_succ_le_self 1
    ((healthyIffRecruiting (fishing 1 3)).mpr (actualLanding edge).2.1)

/-! ## 7. The body by season

`Between` fixes the season at `4`. For every season `H` and every `P` with `BetweenAt H P`, the
unit on the states reachable from the lakes of `4` and `7` breeders has an inhabited body if and
only if `H ≤ 1` or `H = 4` (`seasonBodyInhabitedIff`). For `H ≤ 1` the guard holds on every such
state and the body is all of them (`shortSeasonBodyAll`); for every other `H ≠ 4` the body is
empty (`seasonBodyEmpty`). The numerals belong to the lakes of `4` and `7`: at `H = 4` the season
equals the small lake's size, and `4` is also the large lake's best safe catch (`bestSafeIff`);
these statements do not separate the two, and no claim is made for other lake sizes. At season
`4` neither start is in the body (`admittedStartsOutsideBody`).
-/

/-- A state reached from the small lake under `raw` is admitted under `P`. -/
theorem admittedOfSmall {H : Nat} {P : Process State Act} (h : BetweenAt H P) {x : State}
    (r : Reach (fleet H raw) (fishing 4 0) x) : Admitted P x :=
  Or.inl (Reach.map (f := fun a => a) h.1 r)

/-- A state reached from the large lake under `raw` is admitted under `P`. -/
theorem admittedOfLarge {H : Nat} {P : Process State Act} (h : BetweenAt H P) {x : State}
    (r : Reach (fleet H raw) (fishing 7 0) x) : Admitted P x :=
  Or.inr (Reach.map (f := fun a => a) h.1 r)

/-- For a season `H ≤ 1`, every admitted state is `Healthy` and in the body: both starts are in
it, and the guard is constant on the admitted states. -/
theorem shortSeasonBodyAll {H : Nat} {P : Process State Act} (h : BetweenAt H P) (hH : H ≤ 1)
    (x : {x : State // Admitted P x}) :
    (admittedUnit P).body x ∧ (admittedUnit P).guard x :=
  have reserve : ∀ y : {x : State // Admitted P x}, catchCount y.1 + 3 ≤ ledger y.1 := fun y =>
    have cap : catchCount y.1 + 3 ≤ 4 :=
      Nat.add_le_add_right (Nat.le_trans (admittedCatchBound (admittedPlantAt h y.2)).1 hH) 3
    (admittedPlantAt h y.2).elim
      (fun r => Nat.le_trans cap (Nat.le_of_eq (plantAudit (Nat.zero_lt_succ 3) r).1.symm))
      (fun r => Nat.le_trans cap
        (Nat.le_trans (Nat.le_add_left 4 3)
          (Nat.le_of_eq (plantAudit (Nat.zero_lt_succ 6) r).1.symm)))
  have inBody : (admittedUnit P).body x :=
    (admittedUnit P).bodyLargest (K := fun _ => True)
      ⟨fun y _ => liveOfReserveAt h y.1 y.2 (reserve y), fun _ _ _ _ _ => True.intro⟩
      (fun _ _ _ _ => True.intro) x True.intro
  ⟨inBody, (liveOfReserveAt h x.1 x.2 (reserve x)).1⟩

/-- For a season `H ≥ 2` other than `4`, the body is empty. -/
theorem seasonBodyEmpty {H : Nat} {P : Process State Act} (h : BetweenAt H P) (two : 2 ≤ H)
    (ne : H ≠ 4) (x : {x : State // Admitted P x}) : ¬ (admittedUnit P).body x := by
  intro hx
  have cert := (admittedUnit P).bodyCert
  let D : State → Prop := fun s => ∃ hs : Admitted P s, (admittedUnit P).body ⟨s, hs⟩
  have dRaw : ∀ {s t : State} {a : Act}, (fleet H raw).step s a t → D s → D t :=
    fun {s t a} st ⟨hs, hb⟩ =>
      have st' := h.1 s a t st
      ⟨hs.step st', cert.1.closed ⟨s, hs⟩ a ⟨t, hs.step st'⟩ st' hb⟩
  have dHealthy : ∀ {s : State}, D s → Healthy s :=
    fun {s} ⟨hs, hb⟩ => (cert.1.within ⟨s, hs⟩ hb).1
  have dFibre : ∀ {t : State}, Admitted P t → catchCount t = catchCount x.1 → D t :=
    fun {t} ht e => ⟨ht, cert.2 x hx ⟨t, ht⟩ e.symm⟩
  have bad13 : ¬ Healthy (fishing 1 3) := Nat.not_succ_le_self 1
  have bad16 : ¬ Healthy (fishing 1 6) := Nat.not_succ_le_self 1
  have badM : ∀ n, ¬ Healthy (moored 1 n) := fun _ => Nat.not_succ_le_self 1
  -- the small lake under `raw`
  have s22Dead : D (fishing 2 2) → False := fun d =>
    match Nat.lt_or_ge 2 H with
    | .inl lt => bad13 (dHealthy (dRaw (Step.land 0 2 lt rfl :
        Step H raw (fishing 2 2) haul (fishing 1 3)) d))
    | .inr ge => badM 2 (dHealthy (dRaw (Step.tieUp 1 2 (Or.inr (Or.inl ge)) :
        Step H raw (fishing 2 2) close (moored 1 2)) d))
  have s31Dead : D (fishing 3 1) → False := fun d =>
    s22Dead (dRaw (Step.land 1 1 (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) two) rfl :
      Step H raw (fishing 3 1) haul (fishing 2 2)) d)
  have s40Dead : D (fishing 4 0) → False := fun d =>
    s31Dead (dRaw (Step.land 2 0 (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) two) rfl :
      Step H raw (fishing 4 0) haul (fishing 3 1)) d)
  -- the large lake under `raw`, for a season of at least `5`
  have l25Dead : 5 ≤ H → D (fishing 2 5) → False := fun _ d =>
    match Nat.lt_or_ge 5 H with
    | .inl lt => bad16 (dHealthy (dRaw (Step.land 0 5 lt rfl :
        Step H raw (fishing 2 5) haul (fishing 1 6)) d))
    | .inr ge => badM 5 (dHealthy (dRaw (Step.tieUp 1 5 (Or.inr (Or.inl ge)) :
        Step H raw (fishing 2 5) close (moored 1 5)) d))
  have l34Dead : 5 ≤ H → D (fishing 3 4) → False := fun five d =>
    l25Dead five (dRaw (Step.land 1 4 five rfl :
      Step H raw (fishing 3 4) haul (fishing 2 5)) d)
  have bound := admittedCatchBound (admittedPlantAt h x.2)
  have go : ∀ n, catchCount x.1 = n → False := fun n hn =>
    match n, hn with
    | 0, e => s40Dead (dFibre (admittedOfSmall h (Reach.refl _ _)) e.symm)
    | 1, e => s31Dead (dFibre (admittedOfSmall h (haulPrefix H raw 4 1 2
        (e ▸ bound.1) (fun _ _ => rfl) rfl)) e.symm)
    | 2, e => s22Dead (dFibre (admittedOfSmall h (haulPrefix H raw 4 2 1
        (e ▸ bound.1) (fun _ _ => rfl) rfl)) e.symm)
    | 3, e => bad13 (dHealthy (dFibre (admittedOfSmall h (haulPrefix H raw 4 3 0
        (e ▸ bound.1) (fun _ _ => rfl) rfl)) e.symm))
    | 4, e =>
      have four : 4 ≤ H := e ▸ bound.1
      l34Dead (Nat.lt_of_le_of_ne four (fun e' => ne e'.symm))
        (dFibre (admittedOfLarge h (haulPrefix H raw 7 4 2 four (fun _ _ => rfl) rfl)) e.symm)
    | 5, e =>
      have five : 5 ≤ H := e ▸ bound.1
      l25Dead five
        (dFibre (admittedOfLarge h (haulPrefix H raw 7 5 1 five (fun _ _ => rfl) rfl)) e.symm)
    | 6, e => bad16 (dHealthy (dFibre (admittedOfLarge h (haulPrefix H raw 7 6 0
        (e ▸ bound.1) (fun _ _ => rfl) rfl)) e.symm))
    | k+7, e => Nat.not_succ_le_self 6
        (Nat.le_trans (Nat.le_add_left 7 k) (e ▸ bound.2))
  exact go _ rfl

/-- For every season `H` and every `P` between the closed loop under `raw` and the plant, the
unit on the states reachable from the lakes of `4` and `7` breeders has an inhabited body if and
only if `H ≤ 1` or `H = 4`. -/
theorem seasonBodyInhabitedIff {H : Nat} {P : Process State Act} (h : BetweenAt H P) :
    (∃ x, (admittedUnit P).body x) ↔ H ≤ 1 ∨ H = 4 :=
  ⟨fun ⟨x, hx⟩ =>
     match Nat.lt_or_ge H 2 with
     | .inl lt => Or.inl (Nat.le_of_lt_succ lt)
     | .inr ge =>
       match Nat.decEq H 4 with
       | isTrue e => Or.inr e
       | isFalse ne => absurd hx (seasonBodyEmpty h ge ne x),
   fun hH => hH.elim
     (fun short => ⟨⟨fishing 4 0, Or.inl (Reach.refl _ _)⟩,
       (shortSeasonBodyAll h short _).1⟩)
     (fun e => by
       subst e
       exact admittedBodyInhabited h)⟩

/-- At season `4` neither admitted start is in the body. -/
theorem admittedStartsOutsideBody {P : Process State Act} (h : Between P) :
    ¬ (admittedUnit P).body ⟨fishing 4 0, Or.inl (Reach.refl _ _)⟩ ∧
    ¬ (admittedUnit P).body ⟨fishing 7 0, Or.inr (Reach.refl _ _)⟩ :=
  ⟨fun hb => Nat.noConfusion ((admittedBodyIff h _).mp hb),
   fun hb => Nat.noConfusion ((admittedBodyIff h _).mp hb)⟩

end Dao.Core.Models.LandedCatch
