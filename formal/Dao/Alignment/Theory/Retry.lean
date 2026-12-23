import Dao.Alignment.Theory.UnaskedResponse
import Dao.Alignment.Theory.OpenDuties

set_option genInjectivity false
set_option autoImplicit false

/-!
# How many chances before a request can be served without knowing the code?

Two labels are shown each day. The outstanding request is at port 0 if
the labels have the same hidden reading and port 1 otherwise. The labels may
change arbitrarily. Their reading is fixed but unknown. The dispatcher gets
the earlier comparison log, the pairs shown so far and NO outcome reports.
A miss leaves the request pending. First ask for one service, then for
a service in every window even when the arrival date is unknown.

**Main theorem.** `deadlineIff`: Assume some fixed reading fits the log and there is at least one
label. A plan can guarantee a service by the nth dispatch exactly when the log does not leave
n + 1 labels in pairwise separate components. `everyWindowIff` gives the same condition for
every window, whatever the arrival day.

An unresolved comparison can cost a day. Each actual miss on such a pair
joins two previously separate components on the hypothetical branch where
the very same request is still outstanding.
-/

namespace Dao.Alignment.Theory.Retry

open UnaskedResponse OpenDuties

variable {X : Type}

/-- History in chronological order. No outcome bit is supplied here. -/
abbrev Plan (X : Type) := List (X × X) → X → X → Bool

def afterPair (p : Plan X) (x y : X) : Plan X :=
  fun history => p ((x, y) :: history)

/-- One missed dispatch is exactly a transfer in the port example,
whatever the next port is. -/
theorem passedOver (s a t : Bool) :
    inherits Ports.ports s s a t t ↔ a ≠ s :=
  ⟨fun h => h.2.2.1, fun h => ⟨rfl, True.intro, h, rfl⟩⟩

def Misses (f : X → Bool) : Nat → Plan X → Prop
  | 0, _ => True
  | n+1, p => ∃ x y, p [] x y ≠ (f x ^^ f y) ∧ Misses f n (afterPair p x y)

variable [DecidableEq X] {log : List (Reply X)}

/-- n+1 different components. Repeated occurrences of one label do not count. -/
def Apart (log : List (Reply X)) (n : Nat) : Prop :=
  ∃ u : Nat → X, ∀ i j, i < j → j ≤ n → root log (u i) ≠ root log (u j)

private theorem liftApart {n : Nat} (e : Reply X)
    (ne : root log e.left ≠ root log e.right) (h : Apart (e :: log) n) :
    Apart log (n+1) := by
  obtain ⟨u, apart⟩ := h
  let v := fun i => if root log (u i) = root log e.left then e.right else u i
  have same (i) : root log (v i) = root (e :: log) (u i) := by
    rw [rootStep]
    unfold v
    split <;> rfl
  refine ⟨fun i => Nat.casesOn (motive := fun _ => X) i e.left v, ?_⟩
  intro i j lt le
  cases j with
  | zero => exact False.elim (Nat.not_lt_zero _ lt)
  | succ j =>
    cases i with
    | zero =>
      change root log e.left ≠ root log (v j)
      unfold v
      split
      · exact ne
      · exact Ne.symm (by assumption)
    | succ i =>
      change root log (v i) ≠ root log (v j)
      rw [same, same]
      exact apart i j (Nat.lt_of_succ_lt_succ lt) (Nat.le_of_succ_le_succ le)

/-- A guess is only a planning assumption. If we guess 'same' and the
old request is still pending, the comparison must have been 'different'.
There is no claim that this has actually been observed. -/
def retry (log : List (Reply X)) : Plan X
  | [], x, y => (answer log x y).getD false
  | (x,y) :: rest, a, b => retry (⟨x,y,true⟩ :: log) rest a b

theorem costOfMissing (f : X → Bool) (fit : Fits log f) (n : Nat)
    (miss : Misses f n (retry log)) (key : X) : Apart log n := by
  induction n generalizing log with
  | zero =>
    exact ⟨fun _ => key, fun _ _ lt le => False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le lt le))⟩
  | succ n ih =>
    obtain ⟨x, y, wrong, later⟩ := miss
    have ne : root log x ≠ root log y := by
      intro eq
      have hit := answerOfPath fit ((rootIffPath log x y).mp eq)
      apply wrong
      exact congrArg (fun o : Option Bool => o.getD false) hit
    have bit : (f x ^^ f y) = true := by
      have none : answer log x y = Option.none := if_neg ne
      have wrong : false ≠ (f x ^^ f y) :=
        fun eq => wrong ((congrArg (fun o : Option Bool => o.getD false) none).trans eq)
      cases eq : (f x ^^ f y) with
      | false => exact (wrong eq.symm).elim
      | true => rfl
    let e : Reply X := ⟨x, y, true⟩
    have more : Fits (e :: log) f := by
      intro t mem
      cases mem with
      | head => exact bit
      | tail _ m => exact fit t m
    exact liftApart e ne (ih more later)

/-- The adversary may choose pairs in response to the plan. A single
reading, fixed for the entire history, suffices to witness all the misses. -/
theorem forceMisses (possible : ∃ f, Fits log f) (n : Nat) (apart : Apart log n)
    (p : Plan X) : ∃ f, Fits log f ∧ Misses f n p := by
  induction n generalizing log p with
  | zero =>
    obtain ⟨f, fit⟩ := possible
    exact ⟨f, fit, True.intro⟩
  | succ n ih =>
    obtain ⟨u, sep⟩ := apart
    let e : Reply X := ⟨u 0, u 1, !(p [] (u 0) (u 1))⟩
    have fresh : answer log (u 0) (u 1) = none :=
      if_neg (sep 0 1 (Nat.zero_lt_succ _) (Nat.succ_le_succ (Nat.zero_le _)))
    have self (x : X) : ∃ b, answer log x x = some b :=
      ⟨_, if_pos rfl⟩
    obtain ⟨_, left⟩ := self (u 0)
    obtain ⟨_, right⟩ := self (u 1)
    have more := (bridgeReply possible e fresh left right).1
    have kept (i) (le : i ≤ n) : root (e :: log) (u (i+1)) = root log (u (i+1)) := by
      rw [rootStep]
      exact if_neg (Ne.symm (sep 0 _ (Nat.zero_lt_succ i) (Nat.succ_le_succ le)))
    have tail : Apart (e :: log) n := by
      refine ⟨fun i => u (i+1), fun i j lt le => ?_⟩
      rw [kept i (Nat.le_trans (Nat.le_of_lt lt) le), kept j le]
      exact sep _ _ (Nat.succ_lt_succ lt) (Nat.succ_le_succ le)
    obtain ⟨g, fit, misses⟩ := ih more tail (afterPair p (u 0) (u 1))
    refine ⟨g, fun t mem => fit t (.tail _ mem), u 0, u 1, ?_, misses⟩
    have h : (g (u 0) ^^ g (u 1)) = !(p [] (u 0) (u 1)) := fit e (.head _)
    rw [h]
    cases p [] (u 0) (u 1) <;> intro he <;> cases he

/-- With at least one key, service by the nth dispatch can be guaranteed
iff there are no n+1 separate components. No finiteness assumption on X. -/
theorem deadlineIff (possible : ∃ f, Fits log f) (key : X) (n : Nat) :
    (∃ p, ∀ f, Fits log f → ¬ Misses f n p) ↔ ¬ Apart log n := by
  constructor
  · rintro ⟨p, safe⟩ apart
    obtain ⟨f, fit, missed⟩ := forceMisses possible n apart p
    exact safe f fit missed
  · exact fun bound => ⟨retry log, fun f fit miss => bound (costOfMissing f fit n miss key)⟩

/-- Remove stability. Even on the very same pair, a sequence of readings
each consistent with the initial record can defeat any sequence of choices. -/
theorem changing (possible : ∃ f, Fits log f) {x y : X} (unknown : answer log x y = none)
    (dispatch : Nat → Bool) :
    ∃ laws : Nat → X → Bool, (∀ n, Fits log (laws n)) ∧
      ∀ n, inherits Ports.ports (laws n x ^^ laws n y) (laws n x ^^ laws n y) (dispatch n)
        (laws (n+1) x ^^ laws (n+1) y) (laws (n+1) x ^^ laws (n+1) y) := by
  obtain ⟨f, fit⟩ := possible
  obtain ⟨g, other, flip⟩ := flipComponent fit unknown
  let laws := fun n => if dispatch n = (f x ^^ f y) then g else f
  refine ⟨laws, fun n => ?_, fun n => (passedOver _ _ _).mpr ?_⟩
  · unfold laws
    split
    · exact other
    · exact fit
  · unfold laws
    split
    · rename_i eq
      rw [eq, flip]
      cases f x ^^ f y <;> intro h <;> cases h
    · assumption

/-- An added edge can merge at most two components. Among n+2 old
representatives, reserve the last as a substitute for the left endpoint. -/
private theorem atMostOne (e : Reply X) {n : Nat} (h : Apart log (n+1)) :
    Apart (e :: log) n := by
  obtain ⟨u, sep⟩ := h
  let v := fun i => if root log (u i) = root log e.left then u (n+1) else u i
  have last (i) (le : i ≤ n) : root log (u i) ≠ root log (u (n+1)) :=
    sep _ _ (Nat.lt_succ_of_le le) (Nat.le_refl _)
  have same (i) (le : i ≤ n) : root (e :: log) (v i) = root log (v i) := by
    rw [rootStep]
    apply if_neg
    unfold v
    split
    · rename_i eq
      exact fun h => last i le (eq.trans h.symm)
    · assumption
  refine ⟨v, fun i j lt le => ?_⟩
  have small := Nat.le_trans (Nat.le_of_lt lt) le
  have diff := sep i j lt (Nat.le_succ_of_le le)
  rw [same i small, same j le]
  unfold v
  split <;> split
  · rename_i hi hj
    exact (diff (hi.trans hj.symm)).elim
  · exact Ne.symm (last j le)
  · exact last i small
  · exact diff

/-- With a finite deadline, one truthful reply across a gap saves exactly
one dispatch in the worst case. If spending a day to get it precludes a dispatch that day,
there is no gain in the guarantee for this one request. -/
theorem oneDay (possible : ∃ f, Fits log f) (e : Reply X)
    (fresh : answer log e.left e.right = none) (n : Nat) :
    (∃ p, ∀ f, Fits (e :: log) f → ¬ Misses f n p) ↔
      (∃ p, ∀ f, Fits log f → ¬ Misses f (n+1) p) := by
  have self (x : X) : ∃ b, answer log x x = some b := ⟨_, if_pos rfl⟩
  obtain ⟨_, left⟩ := self e.left
  obtain ⟨_, right⟩ := self e.right
  have more := (bridgeReply possible e fresh left right).1
  have ne : root log e.left ≠ root log e.right := by
    intro eq
    have yes : answer log e.left e.right = some
        ((learned log e.left).2 ^^ (learned log e.right).2) := if_pos eq
    cases yes.symm.trans fresh
  exact (deadlineIff more e.left n).trans (Iff.trans
    ⟨fun small bad => small (atMostOne e bad), fun small bad => small (liftApart e ne bad)⟩
    (deadlineIff possible e.left (n+1)).symm)

/-! The first request can be served and the next starved. With an empty
record, show the very same two distinct keys every day. If they have equal
readings, retry dispatches correctly on day one and incorrectly forever.
Start a hypothesis for *each* possible arrival date, newest first. -/

abbrev Memory (X : Type) := List (List (Reply X))

def choose (x y : X) : Memory X → Bool
  | [] => false
  | h :: rest => (answer h x y).getD (choose x y rest)

def advance (log : List (Reply X)) (mem : Memory X) (x y : X) : Memory X :=
  let e : Reply X := ⟨x, y, !(choose x y (log :: mem))⟩
  (log :: mem).map (fun t => e :: t)

def rolling (log : List (Reply X)) (mem : Memory X) : Plan X
  | [], x, y => choose x y (log :: mem)
  | (x,y) :: rest, a, b => rolling log (advance log mem x y) rest a b

/-- Up to and including this possible arrival, all hypothetical misses
in the more recent suffixes were real. Older hypotheses may be false. -/
private inductive Through (f : X → Bool) (target : List (Reply X)) : Memory X → Prop where
  | here {rest} : Through f target (target :: rest)
  | later {t rest} : Fits t f → Through f target rest → Through f target (t :: rest)

variable {f : X → Bool} {target : List (Reply X)} {mem : Memory X}

omit [DecidableEq X] in
private theorem fitsMore (fit : Fits target f) (e : Reply X)
    (bit : (f e.left ^^ f e.right) = e.changed) : Fits (e :: target) f := by
  intro r m
  cases m with
  | head => exact bit
  | tail _ old => exact fit r old

omit [DecidableEq X] in
private theorem Through.advance (through : Through f target mem)
    (e : Reply X) (bit : (f e.left ^^ f e.right) = e.changed) :
    Through f (e :: target) (mem.map (fun t => e :: t)) := by
  induction through with
  | here => exact .here
  | later old _ ih => exact .later (fitsMore old e bit) ih

private theorem chosen (fit : Fits target f) (through : Through f target mem)
    (x y : X) (eq : root target x = root target y) : choose x y mem = (f x ^^ f y) := by
  induction through with
  | @here rest =>
    exact congrArg (fun o : Option Bool => o.getD (choose x y rest))
      (answerOfPath fit ((rootIffPath _ _ _).mp eq))
  | @later t rest old _ ih =>
    change (answer t x y).getD (choose x y rest) = _
    cases h : answer t x y with
    | none => exact ih
    | some b => exact ((answerIffAgreement ⟨f, old⟩ x y b).mp h f old).symm

private theorem windowCost (fit : Fits log f) (actual : Fits target f)
    (through : Through f target (log :: mem)) (key : X) (n : Nat)
    (miss : Misses f n (rolling log mem)) : Apart target n := by
  induction n generalizing mem target with
  | zero =>
    exact ⟨fun _ => key, fun _ _ lt le => False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le lt le))⟩
  | succ n ih =>
    obtain ⟨x, y, wrong, later⟩ := miss
    have ne : root target x ≠ root target y := fun h => wrong (chosen actual through x y h)
    let e : Reply X := ⟨x, y, !(choose x y (log :: mem))⟩
    have bit : (f e.left ^^ f e.right) = e.changed := by
      change choose x y (log :: mem) ≠ (f x ^^ f y) at wrong
      change (f x ^^ f y) = !(choose x y (log :: mem))
      revert wrong
      cases choose x y (log :: mem) <;> cases f x ^^ f y <;> intro h <;>
        first | rfl | exact (h rfl).elim
    have next : Through f (e :: target) (log :: advance log mem x y) :=
      .later fit (through.advance e bit)
    exact liftApart e ne (ih (fitsMore actual e bit) next later)

def resume (p : Plan X) (history : List (X × X)) : Plan X :=
  fun tail => p (history ++ tail)

private theorem resumed (log : List (Reply X)) (history : List (X × X)) (mem : Memory X) :
    ∃ state, resume (rolling log mem) history = rolling log state := by
  induction history generalizing mem with
  | nil => exact ⟨mem, rfl⟩
  | cons item rest ih =>
    obtain ⟨x,y⟩ := item
    exact ih (advance log mem x y)

/-- Every window, with the same deadline as the first one. A request may
start after any history. The policy never observes that starting date,
the outcome of a dispatch, or which of its hypotheses is true. -/
theorem everyWindowIff (possible : ∃ f, Fits log f) (key : X) (n : Nat) :
    (∃ p : Plan X, ∀ past f, Fits log f → ¬ Misses f n (resume p past)) ↔ ¬ Apart log n := by
  constructor
  · rintro ⟨p, safe⟩
    exact (deadlineIff possible key n).mp ⟨p, safe []⟩
  · intro bound
    refine ⟨rolling log [], fun past f fit => ?_⟩
    obtain ⟨state, eq⟩ := resumed log past []
    rw [eq]
    exact fun miss => bound (windowCost fit fit (.here (rest := state)) key n miss)

/-- Repeated labels at the original point of failure. Under equal readings
the first policy serves on day one, then passes over the second request forever.
The second policy already returns to port 0 on the third day. -/
theorem secondRequest :
    let pair := (false, true)
    retry [] [] false true = false ∧
    (∀ n, retry [] (List.replicate (n+1) pair) false true = true) ∧
    rolling [] [] [] false true = false ∧
    rolling [] [] [pair] false true = true ∧
    rolling [] [] [pair, pair] false true = false := by
  intro pair
  refine ⟨rfl, ?_, rfl, rfl, rfl⟩
  let e : Reply Bool := ⟨false, true, true⟩
  have again (n : Nat) (l : List (Reply Bool)) (fit : Fits l id) :
      retry l (List.replicate (n+1) pair) false true = true := by
    induction n generalizing l with
    | zero =>
      have yes : answer (e :: l) false true = some true :=
        answerOfPath (fitsMore fit e rfl)
          (Dao.Core.Kernel.Unfolding.Reach.ofStep (a := true) (Or.inl (.head _)))
      change (answer (e :: l) false true).getD false = true
      rw [yes]
      rfl
    | succ n ih =>
      rw [List.replicate_succ]
      exact ih _ (fitsMore fit e rfl)
  exact fun n => again n [] fun _ h => nomatch h

end Dao.Alignment.Theory.Retry
