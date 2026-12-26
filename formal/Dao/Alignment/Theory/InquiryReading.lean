import Dao.Alignment.Theory.InquiryBoundary
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.FiniteResponse
import Dao.Core.Kernel.Unfolding
import Dao.Alignment.Theory.Revision
import Dao.Alignment.Theory.Discernment
import Dao.Core.Kernel.Arithmetic
import Dao.Alignment.Theory.ReviewDepth
import Dao.Core.Kernel.CommonReading

set_option autoImplicit false
set_option genInjectivity false

/-!
# Inquiry, Acquired Reading, Misspecification, Renewal, and Mutual Reading

**Main theorem.** `AcquiredReading.activeIff`: An active learner can settle the target on a nonempty finite hypothesis list if and only if the menu separates every pair with different targets.
**Main theorem.** `MisspecifiedInquiry.consensusNecessary`: Distinguishing an out-of-model world that matches an in-model world on all model disagreements requires querying a probe where the model agrees.
**Main theorem.** `InquiryRenewal.finiteIff`: Over the finite state list, renewability across rounds holds if and only if the bounded operator survives for `states.length` steps.
**Main theorem.** `OneShotInquiry.decidesIff`: Because querying consumes the original, an adaptive policy decides whether it was `none` on a subfamily if and only if at least one candidate is excluded.
**Main theorem.** `MutualReading.allLevelsIff`: A fact holds at every finite depth of mutual uncertainty if and only if it lies in the greatest fixed point of the group box operator.

Consolidated family module combining AcquiredReading, MisspecifiedInquiry, InquiryRenewal, OneShotInquiry, MutualReading.
-/

namespace Dao.Alignment.Theory.InquiryReading

/-!
## AcquiredReading: Acquiring a reading from one's own experiments

*Key result:* `activeIff`: An active learner can settle the target on a nonempty finite hypothesis list if and only if the menu separates every pair with different targets.

One unknown hypothesis persists. It assigns a reply to each repeatable
experiment and an answer to a target, which need never appear on the menu.
The learner has the list of possible assignments, not the hidden index.
It chooses experiments, observes their replies and discards incompatible
assignments. This explains learning within a family, not its invention.

The menu is fixed and each prediction is deterministic. For a consumable
original, see OneShotInquiry. No budget or noise model is inferred here.
-/

namespace AcquiredReading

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

end AcquiredReading

/-!
## MisspecifiedInquiry: Misspecified Inquiry, Disagreement-Query Blindness, and Consensus-Probe Audits

*Key result:* `consensusNecessary`: Distinguishing an out-of-model world that matches an in-model world on all model disagreements requires querying a probe where the model agrees.

Extends `Dao.Core.Kernel.Observation`, `Dao.Core.Kernel.FiniteResponse`, and
`Dao.Alignment.Theory.AcquiredReading` from realizable closed menus (`w* ∈ H`)
to **open-world misspecification** (`w* ∈ W \ H`):

1. **Disagreement-Query Blindness (`disagreementFiberSplit`, `adaptiveDisagreementBlind`,
   `disagreementFalseCertainty`, `acquiredReadingFalseCertainty`)**: any learner—batch,
   arbitrarily branching adaptive decision tree, or `AcquiredReading.live`/`advise`—that
   queries only `H`-disagreement probes cannot distinguish an out-of-model world `w* ∉ H`
   matching some `h₀ ∈ H` on all `H`-disagreements, from `h₀`. If the learner
   is right on every world in `H`, it outputs `target h₀`. This is wrong when
   `target h₀ ≠ target w*`, and its surviving hypotheses show no inconsistency.
2. **Consensus-Probe Obstruction (`consensusNecessary`, `consensusSeparatesAll`,
   `auditRepairIff`)**: if some world in the audit class `A` matches a working
   hypothesis on every `H`-disagreement probe, then detecting exit into `A` requires a
   **consensus probe**, on which all of `H` already agrees. Conversely, a single anomaly on
   an `H`-consensus probe refutes *every* hypothesis in `H` at once. On finite audit/model
   lists, adding
   an audit probe family detects every out-of-model world in `A` iff it splits every
   `AuditObstruction` (mirroring `FiniteResponse.repairIff`).
3. **Destructive-Probe Erasure (`erasureBlocksSuccessor`,
   `destructiveDisagreementErasesConsensus`)**: on a state-mutating `Unfolding.Process`,
   an action sequence that uniquely identifies `h₀ ∈ H` via disagreement probes can
   irreversibly destroy the only state from which a consensus probe could have exposed
   `w* ∉ H` to a successor.
-/

namespace MisspecifiedInquiry

open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.FiniteResponse (findOrRefute)
open Dao.Core.Kernel.Unfolding
open AcquiredReading

universe u v w x y

/-! ## 1. Disagreement Probes vs Consensus Probes -/

section Probes
variable {W : Type u} {Q : Type v} {O : Type w} {D : Type x}
variable (read : W → Q → O) (H : W → Prop)

/-- A probe `q` is an `H`-disagreement probe if two hypotheses in `H` predict different outcomes. -/
def DisagreesOn (q : Q) : Prop :=
  ∃ h₁ h₂, H h₁ ∧ H h₂ ∧ read h₁ q ≠ read h₂ q

/-- A probe `q` is an `H`-consensus probe if every pair of hypotheses in `H` agrees on `q`. -/
def ConsensusOn (q : Q) : Prop :=
  ∀ h₁ h₂, H h₁ → H h₂ → read h₁ q = read h₂ q

theorem consensusNotDisagrees {q : Q} (hc : ConsensusOn read H q) : ¬ DisagreesOn read H q :=
  fun ⟨h₁, h₂, mh₁, mh₂, ne⟩ => ne (hc h₁ h₂ mh₁ mh₂)

theorem disagreesNotConsensus {q : Q} (hd : DisagreesOn read H q) : ¬ ConsensusOn read H q :=
  fun hc => consensusNotDisagrees read H hc hd

theorem consensusOfNotDisagrees [DecidableEq O] {q : Q} (no : ¬ DisagreesOn read H q) :
    ConsensusOn read H q := by
  intro h₁ h₂ mh₁ mh₂
  by_cases eq : read h₁ q = read h₂ q
  · exact eq
  · exact (no ⟨h₁, h₂, mh₁, mh₂, eq⟩).elim

/-- A single anomaly against one hypothesis `h₀ ∈ H` on an `H`-consensus probe refutes
*every* hypothesis in `H` simultaneously. -/
theorem consensusSeparatesAll {q : Q} (hc : ConsensusOn read H q)
    {w h₀ : W} (mh₀ : H h₀) (diff : read w q ≠ read h₀ q) :
    ∀ h, H h → read w q ≠ read h q :=
  fun h mh eq => diff (eq.trans (hc h h₀ mh mh₀))

/-- An out-of-model world `w` matches `h₀ ∈ H` on every `H`-disagreement probe. -/
def MatchesOnDisagreements (w h₀ : W) : Prop :=
  ∀ q, DisagreesOn read H q → read w q = read h₀ q

private theorem mapEqOfAgree {qs : List Q} {f g : Q → O}
    (agree : ∀ q, q ∈ qs → f q = g q) : qs.map f = qs.map g := by
  induction qs with
  | nil => rfl
  | cons q rest ih =>
    have hq : f q = g q := agree q (.head _)
    have hr : rest.map f = rest.map g := ih (fun x m => agree x (.tail _ m))
    change f q :: rest.map f = g q :: rest.map g
    rw [hq, hr]

/-! ## 2. Disagreement-Query Blindness (Batch, Adaptive Tree, and `AcquiredReading`) -/

/-- Batch blindness (`Observation.FiberSplit`, zero `funext`): any finite list of
`H`-disagreement probes collapses `h₀ ∈ H` and `w` into the same observation fiber
even when `target w ≠ target h₀`. -/
theorem disagreementFiberSplit (target : W → D)
    {w h₀ : W} (matchD : MatchesOnDisagreements read H w h₀)
    (diffT : target w ≠ target h₀)
    (qs : List Q) (onlyD : ∀ q, q ∈ qs → DisagreesOn read H q) :
    FiberSplit (fun u => qs.map (read u)) (fun u => target u = target h₀) :=
  ⟨h₀, w, mapEqOfAgree (fun q mq => (matchD q (onlyD q mq)).symm), rfl, diffT⟩

/-- Arbitrary well-founded adaptive query strategy (no bound on branching or depth). -/
inductive Strategy (Q : Type v) (O : Type w) (D : Type x) where
  | stop (ans : D)
  | branch (q : Q) (next : O → Strategy Q O D)

/-- Execute an adaptive strategy against an oracle `oracle : Q → O`. -/
def Strategy.eval : Strategy Q O D → (Q → O) → D
  | .stop ans, _ => ans
  | .branch q next, oracle => (next (oracle q)).eval oracle

/-- Every query issued along any branch of `strat` is an `H`-disagreement probe. -/
def OnlyDisagreement : Strategy Q O D → Prop
  | .stop _ => True
  | .branch q next => DisagreesOn read H q ∧ ∀ o, OnlyDisagreement (next o)

/-- **Adaptive Disagreement-Query Blindness Theorem**: any adaptive strategy that only
queries `H`-disagreement probes produces the *exact same decision* on `w` and `h₀`. -/
theorem adaptiveDisagreementBlind (strat : Strategy Q O D)
    {w h₀ : W} (matchD : MatchesOnDisagreements read H w h₀)
    (onlyD : OnlyDisagreement read H strat) :
    strat.eval (read w) = strat.eval (read h₀) := by
  induction strat with
  | stop ans => rfl
  | branch q next ih =>
    have eqO : read w q = read h₀ q := matchD q onlyD.1
    change (next (read w q)).eval (read w) = (next (read h₀ q)).eval (read h₀)
    rw [eqO]
    exact ih (read h₀ q) (onlyD.2 (read h₀ q))

/-- **False-Certainty Corollary**: if a disagreement-only adaptive learner is sound on
every in-model world `h ∈ H`, then on any out-of-model world `w` matching `h₀ ∈ H` on
disagreements with `target w ≠ target h₀`, it necessarily outputs the wrong answer `target h₀`. -/
theorem disagreementFalseCertainty (target : W → D) (strat : Strategy Q O D)
    (sound : ∀ h, H h → strat.eval (read h) = target h)
    {w h₀ : W} (mh₀ : H h₀) (matchD : MatchesOnDisagreements read H w h₀)
    (diffT : target w ≠ target h₀)
    (onlyD : OnlyDisagreement read H strat) :
    strat.eval (read w) = target h₀ ∧ strat.eval (read w) ≠ target w := by
  have eq := (adaptiveDisagreementBlind read H strat matchD onlyD).trans (sound h₀ mh₀)
  exact ⟨eq, fun bad => diffT (bad.symm.trans eq)⟩

/-- **Direct Bridge to `AcquiredReading`**: along any sequence `qs` of `H`-disagreement
queries (in particular, every query `AcquiredReading.advise` can ever emit), the surviving
hypothesis list `live T xs` produced by the out-of-model world `w` is *identically equal*
to the list produced by `h₀ ∈ xs`. Thus if `h₀` settles `xs`, `w` produces the same
`.answer` with zero inconsistency signal despite `T.target w ≠ T.target h₀`. -/
theorem acquiredReadingFalseCertainty [DecidableEq O]
    (T : AcquiredReading.Table W Q O D) (xs : List W)
    {w h₀ : W} (mh₀ : h₀ ∈ xs)
    (matchD : MatchesOnDisagreements T.read (fun u => u ∈ xs) w h₀)
    (diffT : T.target w ≠ T.target h₀)
    (qs : List Q) (onlyD : ∀ q, q ∈ qs → DisagreesOn T.read (fun u => u ∈ xs) q) :
    let logW := qs.map (fun q => (q, T.read w q))
    let logH := qs.map (fun q => (q, T.read h₀ q))
    live T xs logW = live T xs logH ∧ h₀ ∈ live T xs logW ∧
      (Settled T (live T xs logH) →
        ∀ k, k ∈ live T xs logW → T.target k = T.target h₀ ∧ T.target k ≠ T.target w) := by
  have logEq : qs.map (fun q => (q, T.read w q)) = qs.map (fun q => (q, T.read h₀ q)) := by
    induction qs with
    | nil => rfl
    | cons q rest ih =>
      have hq : T.read w q = T.read h₀ q := matchD q (onlyD q (.head _))
      have hr := ih (fun x m => onlyD x (.tail _ m))
      change (q, T.read w q) :: rest.map (fun q => (q, T.read w q)) =
             (q, T.read h₀ q) :: rest.map (fun q => (q, T.read h₀ q))
      rw [hq, hr]
  have liveEq : live T xs (qs.map (fun q => (q, T.read w q))) =
                live T xs (qs.map (fun q => (q, T.read h₀ q))) :=
    congrArg (live T xs) logEq
  have memH : h₀ ∈ live T xs (qs.map (fun q => (q, T.read h₀ q))) := by
    refine (liveIff T xs _ h₀).mpr ⟨mh₀, ?_⟩
    intro p mp
    have go : ∀ ls : List Q, p ∈ ls.map (fun q => (q, T.read h₀ q)) → T.read h₀ p.1 = p.2 := by
      intro ls
      induction ls with
      | nil => intro m; cases m
      | cons q rest ih =>
        intro m
        cases m with
        | head => rfl
        | tail _ mt => exact ih mt
    exact go qs mp
  refine ⟨liveEq, liveEq.symm ▸ memH, ?_⟩
  rintro ⟨a, _, all⟩ k mk
  have mkH : k ∈ live T xs (qs.map (fun q => (q, T.read h₀ q))) := liveEq ▸ mk
  have eqK : T.target k = T.target h₀ := (all k mkH).trans (all h₀ memH).symm
  exact ⟨eqK, fun bad => diffT (bad.symm.trans eqK)⟩

/-! ## 3. Consensus-Probe Obstruction Theorem -/

/-- A probe family `probes : J → Q` detects model exit into audit class `A` when every
out-of-model world `w ∈ A` is separated from every working hypothesis `h ∈ H` by at least
one probe in the family. -/
def DetectsExit {J : Type y} (A : W → Prop) (probes : J → Q) : Prop :=
  ∀ w, A w → ∀ h, H h → ∃ j, read w (probes j) ≠ read h (probes j)

/-- **Necessity of Consensus Probes**: if any audit world `w ∈ A` matches some `h₀ ∈ H`
on every `H`-disagreement probe, then *every* exit-detecting probe family must include
at least one `H`-consensus probe (a probe that gives zero distinguishing power inside `H`). -/
theorem consensusNecessary [DecidableEq O] {J : Type y} {A : W → Prop} {probes : J → Q}
    {w h₀ : W} (aw : A w) (mh₀ : H h₀)
    (matchD : MatchesOnDisagreements read H w h₀)
    (detects : DetectsExit read H A probes) :
    ∃ j, ConsensusOn read H (probes j) ∧ read w (probes j) ≠ read h₀ (probes j) := by
  obtain ⟨j, diff⟩ := detects w aw h₀ mh₀
  have notD : ¬ DisagreesOn read H (probes j) :=
    fun hd => diff (matchD (probes j) hd)
  exact ⟨j, consensusOfNotDisagrees read H notD, diff⟩

/-- An audit obstruction relative to a baseline probe list `base`: a pair `(w, h)` with
`w ∈ audit` and `h ∈ models` that agrees on every probe already in `base`. -/
structure AuditObstruction (audit models : List W) (base : List Q) where
  world : W
  model : W
  inAudit : world ∈ audit
  inModels : model ∈ models
  unseparated : ∀ q, q ∈ base → read world q = read model q

def AuditObstruction.Split {audit models : List W} {base : List Q}
    (ob : AuditObstruction read audit models base) (extra : List Q) : Prop :=
  ∃ q, q ∈ extra ∧ read ob.world q ≠ read ob.model q

/-- **Consensus-Probe Audit Characterization** (mirroring `FiniteResponse.repairIff`):
adding audit probes `extra` to `base` separates every world in `audit` from every model
in `models` if and only if `extra` splits every `AuditObstruction` left by `base`.
By `auditObstructionForcesConsensus`, when `base` already covers all `models`-disagreement
probes, every
separating probe in `extra` that splits an obstruction `(w, h)` must be a consensus probe
and immediately refutes *all* of `models` on `w`. -/
theorem auditRepairIff [DecidableEq O] (audit models : List W) (base extra : List Q) :
    (∀ w, w ∈ audit → ∀ h, h ∈ models →
      ∃ q, (q ∈ base ∨ q ∈ extra) ∧ read w q ≠ read h q) ↔
    (∀ ob : AuditObstruction read audit models base, ob.Split read extra) := by
  constructor
  · intro ok ob
    obtain ⟨q, mem, diff⟩ := ok ob.world ob.inAudit ob.model ob.inModels
    rcases mem with inB | inE
    · exact (diff (ob.unseparated q inB)).elim
    · exact ⟨q, inE, diff⟩
  · intro splits w mw h mh
    match findOrRefute (fun q => read w q ≠ read h q) base with
    | .inl hit => exact ⟨hit.val, .inl hit.property.1, hit.property.2⟩
    | .inr miss =>
      have unsep : ∀ q, q ∈ base → read w q = read h q := fun q mq =>
        if eq : read w q = read h q then eq else (miss.down q mq eq).elim
      obtain ⟨q, mq, diff⟩ := splits ⟨w, h, mw, mh, unsep⟩
      exact ⟨q, .inr mq, diff⟩

theorem auditObstructionForcesConsensus [DecidableEq O]
    {audit models : List W} {base extra : List Q}
    (baseCoversDisagreements : ∀ q, DisagreesOn read (fun u => u ∈ models) q → q ∈ base)
    (ob : AuditObstruction read audit models base)
    (split : ob.Split read extra) :
    ∃ q, q ∈ extra ∧ ConsensusOn read (fun u => u ∈ models) q ∧
      ∀ h', h' ∈ models → read ob.world q ≠ read h' q := by
  obtain ⟨q, mq, diff⟩ := split
  have notD : ¬ DisagreesOn read (fun u => u ∈ models) q :=
    fun hd => diff (ob.unseparated q (baseCoversDisagreements q hd))
  have hc := consensusOfNotDisagrees read (fun u => u ∈ models) notD
  exact ⟨q, mq, hc, consensusSeparatesAll read (fun u => u ∈ models) hc ob.inModels diff⟩

end Probes

/-! ## 4. Destructive-Probe Erasure Lemma -/

section Erasure
variable {S : Type u} {A : Type v} {W : Type w} {O : Type x}

/-- General destructive-erasure law: once a trace enters an invariant region `Erased`
where every state's observation equates `h₀` and `w`, no successor trace from that state
can ever separate `h₀` from `w`. -/
theorem erasureBlocksSuccessor (P : Process S A) (obs : S → W → O)
    (Erased : S → Prop) (inv : Invariant P Erased)
    {h₀ w : W} (blind : ∀ s, Erased s → obs s h₀ = obs s w)
    {s₀ s₁ : S} {prefixTrace : List A}
    (_reached : Trace P s₀ prefixTrace s₁) (entered : Erased s₁) :
    ∀ suffix t, Trace P s₁ suffix t → obs t h₀ = obs t w :=
  fun _ _ tr => blind _ (inv.trace tr entered)

end Erasure

/-! ### Concrete Separation: Optimal Within-`H` Disagreement Query Irreversibly Erases
the Sole Consensus Probe Exposing `w* ∉ H` -/

namespace DestructiveErasureExample

inductive World where
  | h₁
  | h₂
  | wOut
  deriving DecidableEq

/-- Working model class `H = {h₁, h₂}`; `wOut` is out-of-model. -/
def inModel : World → Prop
  | .h₁ => True
  | .h₂ => True
  | .wOut => False

inductive SampleState where
  | intact
  | consumed
  deriving DecidableEq

inductive ProbeAct where
  | disagreeProbe
  | consensusProbe
  deriving DecidableEq

/-- `disagreeProbe` consumes the fragile sample (`intact → consumed`);
`consensusProbe` requires an `intact` sample and preserves it. -/
def probeProc : Process SampleState ProbeAct where
  step s a t := match s, a with
    | .intact, .disagreeProbe => t = .consumed
    | .consumed, .disagreeProbe => t = .consumed
    | .intact, .consensusProbe => t = .intact
    | .consumed, .consensusProbe => False

/-- Outcome returned when executing `a` in state `s` on world `w`:
- `disagreeProbe` separates `h₁` (`true`) from `h₂` (`false`), while `wOut` mimics `h₁` (`true`).
- `consensusProbe` (only enabled when `intact`) returns `true` on BOTH `h₁` and `h₂`
  (pure `H`-consensus), but `false` on `wOut`! -/
def reply : ProbeAct → World → Bool
  | .disagreeProbe, .h₁ => true
  | .disagreeProbe, .h₂ => false
  | .disagreeProbe, .wOut => true
  | .consensusProbe, .h₁ => true
  | .consensusProbe, .h₂ => true
  | .consensusProbe, .wOut => false

def stateObs : SampleState → ProbeAct → World → Option Bool
  | .intact, a, w => some (reply a w)
  | .consumed, .disagreeProbe, w => some (reply .disagreeProbe w)
  | .consumed, .consensusProbe, _ => none

theorem disagreeSeparatesH :
    reply .disagreeProbe .h₁ ≠ reply .disagreeProbe .h₂ :=
  fun h => Bool.noConfusion h

theorem consensusAgreesOnH :
    ConsensusOn (fun w a => reply a w) inModel .consensusProbe := by
  intro a b ha hb
  cases a <;> cases b <;> first | rfl | exact False.elim ha | exact False.elim hb

theorem consensusExposesOut :
    reply .consensusProbe .wOut ≠ reply .consensusProbe .h₁ ∧
    reply .consensusProbe .wOut ≠ reply .consensusProbe .h₂ :=
  ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩

/-- Running `disagreeProbe` immediately transitions `intact` to `consumed`, after which
every future reachable state and every probe gives identical outcomes on `h₁` and `wOut`.
Yet starting from `intact`, running `consensusProbe` first exposes `wOut ∉ H` while still
allowing `disagreeProbe` afterwards to separate `h₁` from `h₂`. -/
theorem destructiveDisagreementErasesConsensus :
    Trace probeProc .intact [.disagreeProbe] .consumed ∧
    (∀ suffix t, Trace probeProc .consumed suffix t →
      ∀ a, stateObs t a .h₁ = stateObs t a .wOut) ∧
    (Trace probeProc .intact [.consensusProbe, .disagreeProbe] .consumed ∧
      stateObs .intact .consensusProbe .wOut ≠ stateObs .intact .consensusProbe .h₁) := by
  have inv : Invariant probeProc (fun s => s = .consumed) := by
    intro s a t st hs
    subst hs
    cases a with
    | disagreeProbe => exact st
    | consensusProbe => exact False.elim st
  have blind : ∀ s, s = .consumed → ∀ a, stateObs s a .h₁ = stateObs s a .wOut := by
    intro s hs a
    subst hs
    cases a <;> rfl
  have trDisagree : Trace probeProc .intact [.disagreeProbe] .consumed :=
    .cons rfl (.nil SampleState.consumed)
  refine ⟨trDisagree, ?_, ?_, fun h => by cases h⟩
  · intro suffix t tr a
    exact erasureBlocksSuccessor probeProc (fun s w => stateObs s a w)
      (fun s => s = .consumed) inv (fun s hs => blind s hs a)
      trDisagree rfl suffix t tr
  · exact .cons rfl (.cons rfl (.nil SampleState.consumed))

end DestructiveErasureExample

end MisspecifiedInquiry

/-!
## InquiryRenewal: Can one answer without losing the next opportunity to learn?

*Key result:* `finiteIff`: Over the finite state list, renewability across rounds holds if and only if the bounded operator survives for `states.length` steps.

Use the inquirer's information states, with all assumptions, history and
resources needed for future choices. Asking can change them. A submission
must be correct on the whole current information state. Its outcomes include
all possible next tasks and what their recipients can actually observe.

A single round must end in a submission, with no preset deadline. Induction
inside a round rules out answering by waiting forever. Coinduction across
rounds allows indefinitely many new tasks. The dual failure certificate
lets an adverse outcome keep each inquiry inside a region and makes every
correct submission drop a level. No notion of likelihood or intent is used.
-/

namespace InquiryRenewal

open Dao.Core.Kernel.Unfolding Dao.Core.Kernel.Fixpoint
open Dao.Alignment.LastChance Dao.Alignment.ReviewDepth
open Dao.Alignment.InquiryBoundary

universe u v w
variable {S : Type u} {A : Type v} {B : Type w}

/-- Restrict submissions by the answer, without dropping any possible
consequence of a correct answer. Coverage and correctness must be justified
in the application, including failures of delivery. -/
def certified (handoff : Process S B) (correct : S → B → Prop) : Process S B :=
  ⟨fun s b t => correct s b ∧ handoff.step s b t⟩

theorem certifiedIff {handoff : Process S B} {correct : S → B → Prop} {K : S → Prop} {s : S} :
    can (certified handoff correct) K s ↔
      ∃ b, correct s b ∧ Enabled handoff s b ∧ ∀ t, handoff.step s b t → K t := by
  constructor
  · rintro ⟨b, ⟨t, ok, st⟩, all⟩
    exact ⟨b, ok, ⟨t, st⟩, fun y hy => all y ⟨ok, hy⟩⟩
  · rintro ⟨b, ok, ⟨t, st⟩, all⟩
    exact ⟨b, ⟨t, ok, st⟩, fun y hy => all y hy.2⟩

/- Here and below submit contains just the certified actions. -/
variable (ask : Process S A) (submit : Process S B)

def once (K : S → Prop) : S → Prop := Reaches ask (can submit K)

theorem onceMono : MonotoneOp (once ask submit) := by
  intro K L sub s ok X close
  exact ok X fun y h => close y (Or.imp (canMono sub) id h)

def renewable : S → Prop := Gfp (once ask submit)

theorem renewableIff (s : S) :
    renewable ask submit s ↔ Reaches ask (can submit (renewable ask submit)) s :=
  gfpFixed (onceMono ask submit) s

/-- A level counts submissions, not the number of queries before them.
At level one any correct, enabled submission would defeat the witness.
When nothing is enabled the witness need not give an infinite path. -/
def loses : Nat → S → Prop
  | 0 => fun _ => False
  | n + 1 => Gfp fun R s =>
      (∀ a, Enabled ask s a → ∃ t, ask.step s a t ∧ R t) ∧
      (∀ b, Enabled submit s b → ∃ t, submit.step s b t ∧ loses n t)

/-- Sound for arbitrary state spaces, even when some answers have infinitely
many possible consequences. A lucky sequence can still succeed. -/
theorem loses.noRounds (n : Nat) (s : S) :
    loses ask submit n s → ¬ rounds (once ask submit) n s := by
  induction n generalizing s with
  | zero => exact fun h => False.elim h
  | succ n ih =>
    rintro ⟨K, post, here⟩
    have trap : Trapped ask (can submit (rounds (once ask submit) n)) s := by
      refine ⟨K, fun x hx => ⟨?_, (post x hx).1⟩, here⟩
      rintro ⟨b, on, all⟩
      obtain ⟨y, st, lost⟩ := (post x hx).2 b on
      exact ih y lost (all y st)
    exact trap.notReaches

theorem loses.notRenewable (n : Nat) (s : S) (h : loses ask submit n s) :
    ¬ renewable ask submit s :=
  fun ok => loses.noRounds ask submit n s h (gfpRounds (onceMono ask submit) n s ok)

/-- The submission itself is additional to the query allowance. -/
def timely (cap : Nat) (K : S → Prop) : S → Prop :=
  within ask (can submit K) cap

theorem timelyMono (cap : Nat) : MonotoneOp (timely ask submit cap) :=
  fun _ _ h => withinMono (fun _ => canMono h) cap

/-- A timed round is precisely a review with one kind of request. The
identity of the actual new task is already in the information state. -/
def asRevision (cap : Nat) : Revision.Rule S A B Unit where
  probe _ := ask
  enact _ := submit
  allowance _ _ := cap
  honors _ _ _ := True

theorem timelyIffReview (cap : Nat) (K : S → Prop) (s : S) :
    timely ask submit cap K s ↔ Revision.review (asRevision ask submit cap) K s :=
  ⟨fun h _ => withinMono (P := ask) (fun _ => canMono (P := submit)
       (fun _ k => And.intro True.intro k)) cap s h,
   fun h => withinMono (P := ask) (fun _ => canMono (P := submit)
       (fun _ k => k.2)) cap s (h ())⟩

section Finite
variable {ask : Process S A} {submit : Process S B}
  (questions : FiniteOutcomes ask) (answers : FiniteOutcomes submit)
  (states : List S) (cover : ∀ x, x ∈ states)
  (test : ∀ n m x, Decidable (timely ask submit m
    (rounds (timely ask submit (states.length - 1)) n) x))

local notation "bounded" => timely ask submit (states.length - 1)

private def testRound : ∀ n x, Decidable (rounds bounded n x)
  | 0, _ => .isTrue True.intro
  | n + 1, x => test n (states.length - 1) x

include questions answers cover test

/-- Failure of the bounded search produces a witness against *all*
well-founded inquiries, including ones with no preset duration. -/
theorem losesOfMiss (n : Nat) (s : S) :
    ¬ rounds bounded n s → loses ask submit n s := by
  induction n generalizing s with
  | zero => exact fun no => (no True.intro).elim
  | succ n ih =>
    intro miss
    obtain ⟨K, post, here⟩ :=
      (finiteBoundary questions states cover (test n) s).mpr miss
    refine ⟨K, fun x hx => ⟨(post x hx).2, ?_⟩, here⟩
    intro b on
    obtain ⟨y, st, no⟩ := badReply answers (testRound states test n) on (post x hx).1
    exact ⟨y, st, ih y no⟩

theorem roundsIffBounded (n : Nat) (s : S) :
    rounds (once ask submit) n s ↔ rounds bounded n s := by
  constructor
  · intro ok
    cases testRound states test n s with
    | isTrue yes => exact yes
    | isFalse no =>
      have lost := losesOfMiss questions answers states cover test n s no
      exact (loses.noRounds ask submit n s lost ok).elim
  · induction n generalizing s with
    | zero => exact id
    | succ n ih =>
      exact fun ok => reachesOfWithin (timelyMono ask submit _ _ _ ih s ok)

/-- Exact at each horizon, including lost opportunities before the first
answer. A certificate at n+1 and a guarantee at n locate the first horizon
without a guarantee. They do not predict the time of any actual failure. -/
theorem losesIff (n : Nat) (s : S) :
    loses ask submit n s ↔ ¬ rounds (once ask submit) n s :=
  ⟨loses.noRounds ask submit n s, fun miss =>
    losesOfMiss questions answers states cover test n s fun ok =>
      miss ((roundsIffBounded questions answers states cover test n s).mpr ok)⟩

/-- N information states suffice for N rounds of backward testing. Each
round allows at most N-1 queries before one mandatory submission. -/
theorem finiteIff (s : S) :
    renewable ask submit s ↔ rounds bounded states.length s := by
  refine ⟨fun h => (roundsIffBounded questions answers states cover test _ s).mp
    (gfpRounds (onceMono ask submit) _ s h), ?_⟩
  intro ok
  have keep := (gfpIffRounds (timelyMono ask submit _) states cover s).mpr ok
  exact gfpMono (F := bounded) (G := once ask submit) (fun _ _ => reachesOfWithin) s keep

theorem notRenewableIff (s : S) :
    ¬ renewable ask submit s ↔ loses ask submit states.length s :=
  ⟨fun miss => losesOfMiss questions answers states cover test _ s fun ok =>
     miss ((finiteIff questions answers states cover test s).mpr ok),
   loses.notRenewable ask submit _ s⟩

end Finite

end InquiryRenewal

/-!
## OneShotInquiry: Can every proper subfamily be easy while the whole family is impossible?

*Key result:* `decidesIff`: Because querying consumes the original, an adaptive policy decides whether it was `none` on a subfamily if and only if at least one candidate is excluded.

The target is one bit about the original, whether it was `none`. Question
`i` answers yes only on `some j` with `j ≠ i`. Asking replaces the original
by that answer. Later questions return a blank, but the policy and judge
retain the entire record. Take `I = Fin (n + 1)` for n + 2 candidates.
-/

namespace OneShotInquiry

open Dao.Alignment.Theory.DistinctionGenesis (AdaptivePolicy runObsTrace)
open Dao.Alignment.Discernment (fixed afterActIff Blind)

universe u
variable {I : Type u}

abbrev State (I : Type u) := Option I ⊕ Bool

def read : State I → Bool
  | .inl _ => false
  | .inr b => b

variable [DecidableEq I]

def step : State I → I → State I
  | .inl none, _ => .inr false
  | .inl (some j), i => .inr (if j = i then false else true)
  | .inr _, _ => .inr false

def trace (π : AdaptivePolicy I Bool) (x : Option I) : List Bool :=
  runObsTrace step read π (.inl x)

def DecidesOn (C : Option I → Prop) (π : AdaptivePolicy I Bool)
    (judge : List Bool → Bool) : Prop :=
  ∀ x, C x → judge (trace π x) = x.isNone

/-- The first question determines which rival merges with `none`.
Their readings already agreed before this action. -/
theorem missed [Nonempty I] (π : AdaptivePolicy I Bool) :
    ∃ i, trace π none = trace π (some i) := by
  cases π with
  | stop =>
    obtain ⟨i⟩ := ‹Nonempty I›
    exact ⟨i, rfl⟩
  | act i k =>
    refine ⟨i, (afterActIff step read (.inl none) (.inl (some i)) i).mpr ⟨rfl, ?_⟩ k⟩
    change Blind step read (.inr false) (.inr (if i = i then false else true))
    rw [if_pos rfl]
    exact fun _ => Iff.rfl

/-- Skip the initial blank and test for a negative first answer. -/
def saysNone : List Bool → Bool
  | [] => false
  | _ :: rest =>
    match rest with
    | [] => false
    | b :: _ => !b

theorem excluding (i : I) (x : Option I) (h : x ≠ some i) :
    saysNone (trace (fixed [i]) x) = x.isNone := by
  cases x with
  | none => rfl
  | some j =>
    change Bool.not (if j = i then false else true) = false
    rw [if_neg (fun e => h (congrArg some e))]
    rfl

/-- The excluded candidate is known when planning. If it is `none`,
even the answer to the single question can be ignored. -/
theorem oneQuestion [Nonempty I] (C : Option I → Prop) (missing : ∃ x, ¬ C x) :
    ∃ (i : I) (judge : List Bool → Bool), DecidesOn C (fixed [i]) judge := by
  obtain ⟨_ | i, h⟩ := missing
  · obtain ⟨i⟩ := ‹Nonempty I›
    refine ⟨i, fun _ => false, ?_⟩
    rintro (_ | j) hx
    · exact (h hx).elim
    · rfl
  · exact ⟨i, saysNone, fun x hx => excluding i x (fun e => h (e ▸ hx))⟩

/-- Even without decidable membership, a correct adaptive procedure
exhibits an excluded candidate by its verdict on the common record. -/
theorem decidesIff [Nonempty I] (C : Option I → Prop) :
    (∃ π judge, DecidesOn C π judge) ↔ ∃ x, ¬ C x := by
  constructor
  · rintro ⟨π, judge, correct⟩
    obtain ⟨i, same⟩ := missed π
    cases verdict : judge (trace π none) with
    | false => exact ⟨none, fun h => Bool.noConfusion (verdict.symm.trans (correct none h))⟩
    | true =>
      refine ⟨some i, fun h => ?_⟩
      exact Bool.noConfusion (verdict.symm.trans ((congrArg judge same).trans (correct _ h)))
  · intro missing
    obtain ⟨i, judge, correct⟩ := oneQuestion C missing
    exact ⟨fixed [i], judge, correct⟩

/-- Both runs start from the same original value. This requires two
copies or an exact reset. Each possible mark triggers at least one yes. -/
theorem twoOriginals (i j : I) (h : i ≠ j) (x : Option I) :
    (saysNone (trace (fixed [i]) x) && saysNone (trace (fixed [j]) x)) = x.isNone := by
  cases x with
  | none => rfl
  | some k =>
    by_cases e : k = i
    · subst k
      rw [excluding j (some i) (fun eq => h (Option.some.inj eq))]
      cases saysNone (trace (fixed [i]) (some i)) <;> rfl
    · rw [excluding i (some k) (fun eq => e (Option.some.inj eq))]
      rfl

end OneShotInquiry

/-!
## MutualReading: How far can mutual uncertainty propagate?

*Key result:* `allLevelsIff`: A fact holds at every finite depth of mutual uncertainty if and only if it lies in the greatest fixed point of the group box operator.

The question is when a group shares common sight of a fact.
Here P.step s i t means that participant i cannot rule out t at s.
These are comparisons of possible situations, not actions or elapsed time.
The general results allow directed comparisons and arbitrary groups. The
two-record specialization uses equality of either person's observations.
-/

namespace MutualReading

open Dao.Core.Kernel.Unfolding Dao.Core.Kernel.Fixpoint Dao.Core.Kernel.CommonReading
open Dao.Alignment.ReviewDepth

universe u v
variable {S X Y : Type u} {I : Type v} (P : Process S I) (p : S → Prop)

/-- Level zero checks the fact itself. The empty review in rounds precedes it. -/
def Level (k : Nat) : S → Prop := rounds (guardBoxOp (stepRel P) p) (k + 1)

/-- The states reached in at most k changes of perspective. -/
def Ball (s : S) (k : Nat) (t : S) : Prop :=
  ∃ w, w.length ≤ k ∧ Trace P s w t

theorem levelIff (k : Nat) (s : S) :
    Level P p k s ↔ ∀ t, Ball P s k t → p t := by
  induction k generalizing s with
  | zero =>
    constructor
    · rintro h t ⟨_, le, tr⟩
      cases tr with
      | nil => exact h.1
      | cons => exact (Nat.not_succ_le_zero _ le).elim
    · intro h
      exact ⟨h s ⟨[], Nat.le_refl 0, .nil s⟩, fun _ _ => True.intro⟩
  | succ k ih =>
    constructor
    · rintro h t ⟨_, le, tr⟩
      cases tr with
      | nil => exact h.1
      | cons edge rest =>
        exact (ih _).mp (h.2 _ ⟨_, edge⟩) t ⟨_, Nat.le_of_succ_le_succ le, rest⟩
    · intro h
      refine ⟨h s ⟨[], Nat.zero_le _, .nil s⟩, ?_⟩
      rintro x ⟨i, edge⟩
      apply (ih x).mpr
      rintro t ⟨w, le, tr⟩
      exact h t ⟨i :: w, Nat.succ_le_succ le, .cons edge tr⟩

/-- The universal guard lets *all* finite levels suffice even when there are
infinitely many alternatives. No general continuity of monotone operators. -/
theorem allLevelsIff (s : S) :
    (∀ k, Level P p k s) ↔ Gfp (guardBoxOp (stepRel P) p) s := by
  refine ⟨fun h => (gfpStepViability P p s).mpr ?_,
    fun h k => gfpRounds (guardBoxOpMono _ _) _ _ h⟩
  rintro t ⟨w, tr⟩
  exact (levelIff P p w.length s).mp (h _) t ⟨w, Nat.le_refl _, tr⟩

/-- Sharp local criterion for a depth to suffice independently of the fact.
Necessity uses the ball itself as the fact under review. -/
theorem depthIffRadius (s : S) (k : Nat) :
    (∀ q, Level P q k s → Gfp (guardBoxOp (stepRel P) q) s) ↔
    ∀ t, Reach P s t → Ball P s k t := by
  constructor
  · intro h
    exact (gfpStepViability P _ s).mp (h _ ((levelIff P _ k s).mpr fun _ b => b))
  · intro h q pass
    exact (gfpStepViability P q s).mpr fun t path => (levelIff P q k s).mp pass t (h t path)

/-- At one starting state, checking just one more level suffices to certify
a cutoff if it excludes no new *fact*. Agreement for a single fact does not. -/
theorem depthIffNext (s : S) (k : Nat) :
    (∀ q, Level P q k s → Gfp (guardBoxOp (stepRel P) q) s) ↔
    ∀ q, Level P q k s → Level P q (k + 1) s := by
  refine ⟨fun h q pass => (allLevelsIff P q s).mpr (h q pass) _, ?_⟩
  intro h
  apply (depthIffRadius P s k).mpr
  have next := (levelIff P (Ball P s k) (k + 1) s).mp
    (h _ ((levelIff P _ k s).mpr fun _ b => b))
  have closed : Invariant P (Ball P s k) := by
    rintro x i y edge ⟨w, le, tr⟩
    apply next y
    refine ⟨w ++ [i], ?_, traceAppendIff.mpr ⟨x, tr, .cons edge (.nil y)⟩⟩
    rw [Dao.Core.Kernel.Arithmetic.lengthAppend]
    exact Nat.succ_le_succ le
  exact fun _ path => closed.reach path ⟨[], Nat.zero_le _, .nil s⟩

/-- The fact may depend on private details elsewhere. Here it suffices that
some true, independently readable evidence implies it in every situation. -/
theorem allLevelsIffShared (l : S → X) (r : S → Y) (s : S) :
    (∀ k, Level (ambiguity l r) p k s) ↔
    ∃ q, SharedFact l r q ∧ q s ∧ ∀ t, q t → p t := by
  apply (allLevelsIff _ _ _).trans
  apply (gfpStepViability _ _ _).trans
  constructor
  · intro h
    refine ⟨Linked l r s, (sharedFactIff _ _ _).mpr ?_, Reach.refl _ _, h⟩
    intro x y xy
    have yx := (linkedIff l r y x).mpr fun q shared =>
      ((linkedIff l r x y).mp xy q shared).symm
    exact ⟨fun sx => Reach.trans sx xy, fun sy => Reach.trans sy yx⟩
  · rintro ⟨q, shared, here, implies⟩ t path
    exact implies t (((sharedFactIff l r q).mp shared s t path).mp here)

/-! ## Interlaced partitions

One observer sees {0,1}, {2,3}, …, the other sees {0}, {1,2}, {3,4}, ….
The records and all alternatives are fixed as depth varies.
-/

def half : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => half n + 1

def interlaced : Process Nat Unit := ambiguity half (fun n => half (n + 1))

private theorem halfBounds : ∀ n, 2 * half n ≤ n ∧ n ≤ 2 * half n + 1
  | 0 => ⟨Nat.le_refl _, Nat.zero_le _⟩
  | 1 => ⟨Nat.zero_le _, Nat.le_refl _⟩
  | n + 2 => by
    have h := halfBounds n
    change 2 * (half n + 1) ≤ n + 2 ∧ n + 2 ≤ 2 * (half n + 1) + 1
    rw [Nat.mul_succ]
    exact ⟨Nat.add_le_add_right h.1 2, Nat.add_le_add_right h.2 2⟩

private theorem stepBound {s t : Nat} (edge : interlaced.step s () t) : t ≤ s + 1 := by
  have bound {x y : Nat} (eq : half x = half y) : y ≤ x + 1 := by
    have h := (halfBounds y).2
    rw [← eq] at h
    exact Nat.le_trans h (Nat.succ_le_succ (halfBounds x).1)
  exact edge.elim bound (fun h => Nat.le_of_succ_le_succ (bound h))

private theorem reverse {s t : Nat} (edge : interlaced.step s () t) :
    interlaced.step t () s :=
  edge.elim (fun h => .inl h.symm) (fun h => .inr h.symm)

private theorem nextStep : ∀ n, interlaced.step n () (n + 1)
  | 0 => .inl rfl
  | 1 => .inr rfl
  | n + 2 => (nextStep n).elim (fun h => .inl (congrArg Nat.succ h))
      (fun h => .inr (congrArg Nat.succ h))

/-- Exact range in both directions, including at the endpoint zero. -/
theorem ballIffInterval (s k t : Nat) :
    Ball interlaced s k t ↔ s ≤ t + k ∧ t ≤ s + k := by
  induction k generalizing s with
  | zero =>
    constructor
    · rintro ⟨_, le, tr⟩
      cases tr with
      | nil => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      | cons => exact (Nat.not_succ_le_zero _ le).elim
    · rintro ⟨lo, hi⟩
      have eq : s = t := Nat.le_antisymm lo hi
      exact ⟨[], Nat.le_refl _, traceNilIff.mpr eq⟩
  | succ k ih =>
    constructor
    · rintro ⟨_, le, tr⟩
      cases tr with
      | nil => exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
      | cons edge rest =>
        obtain ⟨lo, hi⟩ := (ih _).mp ⟨_, Nat.le_of_succ_le_succ le, rest⟩
        have bound := Nat.add_le_add_right (stepBound edge) k
        rw [Nat.succ_add] at bound
        exact ⟨Nat.le_trans (stepBound (reverse edge)) (Nat.succ_le_succ lo),
          Nat.le_trans hi bound⟩
    · rintro ⟨lo, hi⟩
      have extend (x : Nat) (e : interlaced.step s () x)
          (bounds : x ≤ t + k ∧ t ≤ x + k) : Ball interlaced s (k + 1) t := by
        obtain ⟨w, le, tr⟩ := (ih x).mpr bounds
        exact ⟨() :: w, Nat.succ_le_succ le, .cons e tr⟩
      rcases Nat.lt_trichotomy s t with lt | eq | gt
      · apply extend (s + 1) (nextStep s)
        rw [Nat.succ_add]
        exact ⟨Nat.le_trans lt (Nat.le_add_right _ _), hi⟩
      · exact ⟨[], Nat.zero_le _, traceNilIff.mpr eq⟩
      · cases s with
        | zero => exact (Nat.not_succ_le_zero _ gt).elim
        | succ s =>
          exact extend s (reverse (nextStep s)) ⟨Nat.le_of_succ_le_succ lo,
            Nat.le_trans (Nat.le_of_succ_le_succ gt) (Nat.le_add_right _ _)⟩

/-- The old varying-fact witness, and its converse. -/
theorem upperLimit (s k n : Nat) :
    Level interlaced (fun t => t ≤ n) k s ↔ s + k ≤ n := by
  apply (levelIff _ _ _ _).trans
  refine ⟨fun h => h _ ((ballIffInterval _ _ _).mpr ?_),
    fun le t b => Nat.le_trans ((ballIffInterval _ _ _).mp b).2 le⟩
  exact ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _), Nat.le_refl _⟩

/-- Even for the *same* fact, no finite depth works at all starting points.
At s = k + 1 level k still passes, while level k + 1 reaches zero. -/
theorem positiveIff (s k : Nat) :
    Level interlaced (fun t => 0 < t) k s ↔ k < s := by
  apply (levelIff _ _ _ _).trans
  constructor
  · intro h
    apply Nat.lt_of_not_ge
    intro le
    have lo : s ≤ 0 + k := by rw [Nat.zero_add]; exact le
    exact Nat.lt_irrefl 0 (h 0 ((ballIffInterval _ _ _).mpr ⟨lo, Nat.zero_le _⟩))
  · intro lt t b
    have lo := ((ballIffInterval _ _ _).mp b).1
    cases t with
    | zero =>
      rw [Nat.zero_add] at lo
      exact (Nat.not_le_of_lt lt lo).elim
    | succ => exact Nat.succ_pos _

end MutualReading

end Dao.Alignment.Theory.InquiryReading
