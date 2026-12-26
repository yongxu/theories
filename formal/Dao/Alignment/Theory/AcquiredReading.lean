import Dao.Alignment.Theory.InquiryBoundary

set_option genInjectivity false
set_option autoImplicit false

/-!
# Acquiring a reading from one's own experiments

**Main theorem.** `activeIff`: An active learner can settle the target on a nonempty finite hypothesis list if and only if the menu separates every pair with different targets.

One unknown hypothesis persists. It assigns a reply to each repeatable
experiment and an answer to a target, which need never appear on the menu.
The learner has the list of possible assignments, not the hidden index.
It chooses experiments, observes their replies and discards incompatible
assignments. This explains learning within a family, not its invention.

The menu is fixed and each prediction is deterministic. For a consumable
original, see OneShotInquiry. No budget or noise model is inferred here.
-/

namespace Dao.Alignment.AcquiredReading

open Dao.Core.Kernel.Unfolding Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.FiniteResponse (findOrRefute)
open Dao.Alignment.LastChance Dao.Alignment.InquiryBoundary

universe u v w z

structure Table (H : Type u) (Q : Type v) (R : Type w) (Y : Type z) where
  menu : List Q
  read : H → Q → R
  target : H → Y

variable {H : Type u} {Q : Type v} {R : Type w} {Y : Type z}
variable (T : Table H Q R Y)

/-- An inconsistent record never certifies an answer. -/
def Settled (xs : List H) : Prop :=
  ∃ h ∈ xs, ∀ k ∈ xs, T.target k = T.target h

def Separated (xs : List H) : Prop :=
  ∀ h ∈ xs, ∀ k ∈ xs, T.target h ≠ T.target k →
    ∃ q ∈ T.menu, T.read h q ≠ T.read k q

def Split (xs : List H) (q : Q) : Prop :=
  ∃ h ∈ xs, ∃ k ∈ xs, T.target h ≠ T.target k ∧ T.read h q ≠ T.read k q

section Update
variable [DecidableEq R]

def receive (q : Q) (r : R) : List H → List H
  | [] => []
  | h :: hs =>
    let rest := receive q r hs
    if T.read h q = r then h :: rest else rest

theorem memReceive (q : Q) (r : R) (xs : List H) (k : H) :
    k ∈ receive T q r xs ↔ k ∈ xs ∧ T.read k q = r := by
  induction xs with
  | nil => exact ⟨(fun m => nomatch m), fun h => nomatch h.1⟩
  | cons h hs ih =>
    change k ∈ (if T.read h q = r then h :: receive T q r hs else receive T q r hs) ↔ _
    by_cases e : T.read h q = r
    · rw [itePos' e]
      constructor
      · intro m
        cases m with
        | head => exact ⟨.head _, e⟩
        | tail _ m => exact ⟨.tail _ (ih.mp m).1, (ih.mp m).2⟩
      · rintro ⟨m, eq⟩
        cases m with
        | head => exact .head _
        | tail _ m => exact .tail _ (ih.mpr ⟨m, eq⟩)
    · rw [iteNeg' e]
      refine ⟨fun m => ⟨.tail _ (ih.mp m).1, (ih.mp m).2⟩, ?_⟩
      rintro ⟨m, eq⟩
      cases m with
      | head => exact (e eq).elim
      | tail _ m => exact ih.mpr ⟨m, eq⟩

/-- The latest experiment is at the head. -/
def live (xs : List H) : List (Q × R) → List H
  | [] => xs
  | (q, r) :: past => receive T q r (live xs past)

/-- A fixed true candidate survives every faithful experience, along with
every alternative still predicting all the same replies. -/
theorem liveIff (xs : List H) (log : List (Q × R)) (h : H) :
    h ∈ live T xs log ↔ h ∈ xs ∧ ∀ p ∈ log, T.read h p.1 = p.2 := by
  induction log with
  | nil => exact ⟨fun m => ⟨m, fun _ e => nomatch e⟩, And.left⟩
  | cons p ps ih =>
    obtain ⟨q, r⟩ := p
    refine (memReceive T q r _ h).trans ?_
    constructor
    · rintro ⟨m, e⟩
      refine ⟨(ih.mp m).1, ?_⟩
      intro p hp
      cases hp with
      | head => exact e
      | tail _ hp => exact (ih.mp m).2 _ hp
    · exact fun ⟨m, all⟩ => ⟨ih.mpr ⟨m, fun p hp => all p (.tail _ hp)⟩, all _ (.head _)⟩

theorem splitIsNew {xs : List H} {log : List (Q × R)} {q : Q}
    (useful : Split T (live T xs log) q) (r : R) : (q, r) ∉ log := by
  obtain ⟨h, mh, k, mk, _, diff⟩ := useful
  exact fun m => diff (((liveIff T xs log h).mp mh).2 _ m |>.trans
    (((liveIff T xs log k).mp mk).2 _ m).symm)

private theorem size (q : Q) (r : R) (xs : List H) :
    (receive T q r xs).length ≤ xs.length ∧
      ∀ k ∈ xs, T.read k q ≠ r → (receive T q r xs).length < xs.length := by
  induction xs with
  | nil => exact ⟨Nat.le_refl _, fun _ m => nomatch m⟩
  | cons h hs ih =>
    have step : receive T q r (h :: hs) =
        if T.read h q = r then h :: receive T q r hs else receive T q r hs := rfl
    by_cases e : T.read h q = r
    · rw [step, itePos' e]
      refine ⟨Nat.succ_le_succ ih.1, ?_⟩
      intro k m d
      cases m with
      | head => exact (d e).elim
      | tail _ m => exact Nat.succ_lt_succ (ih.2 k m d)
    · rw [step, iteNeg' e]
      exact ⟨Nat.le.step ih.1, fun _ _ _ => Nat.lt_succ_of_le ih.1⟩

theorem shrinks {xs : List H} {q : Q} (split : Split T xs q) (r : R) :
    (receive T q r xs).length < xs.length := by
  obtain ⟨h, mh, k, mk, _, diff⟩ := split
  by_cases e : T.read h q = r
  · exact (size T q r xs).2 k mk (fun eq => diff (e.trans eq.symm))
  · exact (size T q r xs).2 h mh e

/-- Only replies predicted by some remaining candidate are possible.
Different candidates giving that same reply induce the same next state. -/
def process : Process (List H) Q where
  step xs q ys := q ∈ T.menu ∧ ∃ h ∈ xs, ys = receive T q (T.read h q) xs

theorem trappedOfPair {xs : List H} {h k : H} (mh : h ∈ xs) (mk : k ∈ xs)
    (diff : T.target h ≠ T.target k) (same : ∀ q ∈ T.menu, T.read h q = T.read k q) :
    Trapped (process T) (Settled T) xs := by
  refine ⟨fun ys => h ∈ ys ∧ k ∈ ys, ?_, mh, mk⟩
  rintro ys ⟨hy, ky⟩
  constructor
  · rintro ⟨a, _, ready⟩
    exact diff ((ready h hy).trans (ready k ky).symm)
  · rintro q ⟨_, mq, _⟩
    refine ⟨_, ⟨mq, h, hy, rfl⟩, (memReceive T _ _ _ h).mpr ⟨hy, rfl⟩, ?_⟩
    exact (memReceive T _ _ _ k).mpr ⟨ky, (same q mq).symm⟩

theorem necessary (xs : List H) (ok : Reaches (process T) (Settled T) xs) :
    Separated T xs := by
  intro h mh k mk diff
  cases findOrRefute (fun q => T.read h q ≠ T.read k q) T.menu with
  | inl hit => exact ⟨hit.val, hit.property⟩
  | inr miss =>
    apply False.elim
    apply Trapped.notReaches (trappedOfPair T mh mk diff _) ok
    intro q mq
    if e : T.read h q = T.read k q then exact e else exact (miss.down q mq e).elim

end Update

/-- Either report an inconsistent record, give a certified answer, exhibit
an inseparable pair, or select a new experiment on a live disagreement. -/
inductive Advice (xs : List H) where
  | inconsistent (empty : xs = [])
  | answer (h : H) (mem : h ∈ xs) (sure : ∀ k ∈ xs, T.target k = T.target h)
  | blocked (h k : H) (mh : h ∈ xs) (mk : k ∈ xs) (diff : T.target h ≠ T.target k)
      (same : ∀ q ∈ T.menu, T.read h q = T.read k q)
  | ask (q : Q) (allowed : q ∈ T.menu) (split : Split T xs q)

variable [DecidableEq R] [DecidableEq Y]

/-- Take the first remaining hypothesis provisionally. Find a challenger
to its answer and an experiment on which the two predict different replies.
The true hypothesis is not an input. -/
def advise : (xs : List H) → Advice T xs
  | [] => .inconsistent rfl
  | h :: hs =>
    match findOrRefute (fun k => T.target h ≠ T.target k) hs with
    | .inr no => .answer h (.head _) (by
        intro k m
        cases m with
        | head => rfl
        | tail _ mk =>
          if e : T.target h = T.target k then exact e.symm else exact (no.down k mk e).elim)
    | .inl k =>
      match findOrRefute (fun q => T.read h q ≠ T.read k.val q) T.menu with
      | .inl a => .ask a.val a.property.1
          ⟨h, .head _, k.val, .tail _ k.property.1, k.property.2, a.property.2⟩
      | .inr no => .blocked h k.val (.head _) (.tail _ k.property.1) k.property.2 (by
          intro q mq
          if e : T.read h q = T.read k.val q then exact e else exact (no.down q mq e).elim)

private theorem bySize (n : Nat) (xs : List H) (present : ∃ h, h ∈ xs)
    (sep : Separated T xs) (le : xs.length ≤ n + 1) :
    within (process T) (Settled T) n xs := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => exact (let ⟨_, m⟩ := present; notMemNil m).elim
    | cons h hs =>
      cases hs with
      | nil => exact ⟨h, .head _, fun k mk => congrArg T.target (memSingletonIff.mp mk)⟩
      | cons _ _ => exact (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ le)).elim
  | succ n ih =>
    cases advise T xs with
    | inconsistent e => exact (let ⟨_, m⟩ := present; notMemNil (e ▸ m)).elim
    | answer h mh sure => exact .inl ⟨h, mh, sure⟩
    | blocked h k mh mk diff same =>
      obtain ⟨q, mq, d⟩ := sep h mh k mk diff
      exact (d (same q mq)).elim
    | ask q mq split =>
      obtain ⟨h, mh⟩ := present
      refine .inr ⟨q, ⟨_, mq, h, mh, rfl⟩, ?_⟩
      rintro _ ⟨_, k, mk, rfl⟩
      have keep := memReceive T q (T.read k q) xs
      exact ih _ ⟨k, (keep k).mpr ⟨mk, rfl⟩⟩
        (fun a ma b mb => sep a ((keep a).mp ma).1 b ((keep b).mp mb).1)
        (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (shrinks T split _) le))

theorem bounded (xs : List H) (present : ∃ h, h ∈ xs) (sep : Separated T xs) :
    within (process T) (Settled T) (xs.length - 1) xs := by
  apply bySize T _ xs present sep
  cases xs.length with
  | zero => exact Nat.zero_le _
  | succ _ => exact Nat.le_refl _

/-- Unlimited adaptive investigation succeeds exactly when every pair
requiring different answers has a separating experiment on the menu. -/
theorem activeIff (xs : List H) (present : ∃ h, h ∈ xs) :
    Reaches (process T) (Settled T) xs ↔ Separated T xs :=
  ⟨necessary T xs, fun sep => reachesOfWithin (bounded T xs present sep)⟩

/-! ## Can selecting the next experiment make a strict difference?

An item passes through an unknown channel. Each channel has its own
unknown but stable polarity. Inspecting the item reveals its channel and
a possibly reversed bit. Calibrating one channel with a known zero reveals
that channel's polarity. No calibration directly reports the item's bit.
-/

namespace Calibration

variable {I : Type u}

structure World (I : Type u) where
  channel : I
  item : Bool
  polarity : I → Bool

/-- `none` inspects the new item. `some i` calibrates channel i. -/
def report (s : World I) : Option I → I × Bool
  | none => (s.channel, s.polarity s.channel ^^ s.item)
  | some i => (i, s.polarity i)

def adaptive (ask : Option I → I × Bool) : Bool :=
  let observed := ask none
  observed.2 ^^ (ask (some observed.1)).2

theorem two (s : World I) : adaptive (report s) = s.item := by
  change ((s.polarity s.channel ^^ s.item) ^^ s.polarity s.channel) = s.item
  cases s.polarity s.channel <;> cases s.item <;> rfl

def table (menu : List (Option I)) : Table (World I) (Option I) (I × Bool) Bool :=
  ⟨menu, report, World.item⟩

variable [DecidableEq I]

/-- The same two questions establish settlement in the candidate process.
The channel to calibrate comes from the first reply alone. -/
theorem twoSteps (menu : List (Option I)) (item : none ∈ menu)
    (all : ∀ i, some i ∈ menu) (xs : List (World I)) (present : ∃ s, s ∈ xs) :
    within (process (table menu)) (Settled (table menu)) 2 xs := by
  obtain ⟨s, ms⟩ := present
  refine .inr ⟨none, ⟨_, item, s, ms, rfl⟩, ?_⟩
  rintro _ ⟨_, a, ma, rfl⟩
  let i := (report a none).1
  have first := memReceive (table menu) none (report a none) xs
  refine .inr ⟨some i, ⟨_, all i, a, (first a).mpr ⟨ma, rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨_, b, mb, rfl⟩
  have last := memReceive (table menu) (some i) (report b (some i))
    (receive (table menu) none (report a none) xs)
  refine ⟨b, (last b).mpr ⟨mb, rfl⟩, ?_⟩
  intro c mc
  have obs : report c none = report a none := ((first c).mp ((last c).mp mc).1).2
  have obs' : report b none = report a none := ((first b).mp mb).2
  have ref : report c (some (report a none).1) = report b (some (report a none).1) :=
    ((last c).mp mc).2
  refine (two c).symm.trans (Eq.trans ?_ (two b))
  unfold adaptive
  rw [obs, obs']
  exact congrArg (fun p => (report a none).2 ^^ Prod.snd p) ref

/-- Precommitting to a list gives the reader only those replies. Repeated
questions agree since the world persists. -/
def Fixed (qs : List (Option I)) : Prop :=
  ∃ decode : ((q : Option I) → q ∈ qs → I × Bool) → Bool,
    ∀ s : World I, ∀ r, (∀ q m, r q m = report s q) → decode r = s.item

omit [DecidableEq I] in
private theorem determines {qs : List (Option I)} (ok : Fixed qs) (s t : World I)
    (agree : ∀ q ∈ qs, report s q = report t q) : s.item = t.item := by
  obtain ⟨_, works⟩ := ok
  exact (works s (fun q _ => report s q) (fun _ _ => rfl)).symm.trans
    (works t (fun q _ => report s q) agree)

theorem fixedIff [Nonempty I] (qs : List (Option I)) :
    Fixed qs ↔ none ∈ qs ∧ ∀ i, some i ∈ qs := by
  constructor
  · intro ok
    constructor
    · obtain ⟨i⟩ := ‹Nonempty I›
      letI := Dao.Core.Kernel.FiniteResponse.decideMember (none : Option I) qs
      by_cases h : none ∈ qs
      · exact h
      · refine False.elim (Bool.noConfusion (determines ok
          ⟨i, false, fun _ => false⟩ ⟨i, true, fun _ => false⟩ ?_))
        rintro (_ | j) m
        · exact (h m).elim
        · rfl
    · intro i
      letI := Dao.Core.Kernel.FiniteResponse.decideMember (some i) qs
      by_cases h : some i ∈ qs
      · exact h
      · refine False.elim (Bool.noConfusion (determines ok
          ⟨i, false, fun _ => false⟩ ⟨i, true, fun j => if j = i then true else false⟩ ?_))
        rintro (_ | j) m
        · change (i, false) = (i, (if i = i then true else false) ^^ true)
          rw [itePos' rfl]
          rfl
        · change (j, false) = (j, if j = i then true else false)
          rw [iteNeg' (show j ≠ i from fun e => h (e ▸ m))]
  · rintro ⟨item, all⟩
    refine ⟨fun r => let p := r none item; p.2 ^^ (r (some p.1) (all p.1)).2, ?_⟩
    intro s r good
    dsimp only
    rw [good none item, good _ _]
    exact two s

/-- Even for adaptive algorithms the first question must be fixed. Thus
one question cannot suffice. Any finite set of n distinct channels forces
at least n + 1 questions when all are chosen before inspecting the item. -/
theorem fixedCost [Nonempty I] {qs : List (Option I)} (ok : Fixed qs)
    (channels : List I) (distinct : channels.Nodup) : channels.length < qs.length := by
  have unique : (channels.map some).Nodup := by
    induction channels with
    | nil => exact .nil
    | cons h t ih =>
      cases distinct with
      | cons apart nd =>
        refine .cons ?_ (ih nd)
        intro j m eq
        obtain ⟨k, mk, rfl⟩ := memMapIff.mp m
        exact apart k mk (Option.some.inj eq)
  have full : (none :: channels.map some).Nodup := by
    refine .cons ?_ unique
    intro j m eq
    obtain ⟨_, _, rfl⟩ := memMapIff.mp m
    cases eq
  obtain ⟨item, all⟩ := (fixedIff qs).mp ok
  apply Nat.lt_of_not_ge
  intro le
  have short : qs.length < (none :: channels.map some).length :=
    Nat.lt_succ_of_le (Nat.le_trans le (Nat.le_of_eq (lengthMap some channels).symm))
  obtain ⟨q, _, missing⟩ := (Dao.Core.Kernel.FiniteResponse.sharp _ full).2 qs short
  cases q with
  | none => exact missing none item rfl
  | some i => exact missing _ (all i) rfl

end Calibration

end Dao.Alignment.AcquiredReading
