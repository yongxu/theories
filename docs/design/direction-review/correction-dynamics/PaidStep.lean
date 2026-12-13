import CorrectionMenu
import Funded

/-!
The issuer of an outcome may use the full physical state. The decision
tree cannot. The same transition supplies the receipt, the changed
physical state and every wallet used at its successor. No independent
predicate "can afford the next revision" is supplied.
-/

namespace Correction.Paid
open Generative Generative.InquirySufficiency GeneralInquiry

structure State (X J : Type) where
  body : X
  cash : J → Int

structure Change (X J O : Type) where
  body : X
  receipt : O
  protectedCash : J → Nat
  entries : J → List Int

variable {X J O A R I : Type}

/-- A missing offer also models lack of authority. An offer may depend on
the previous rule, the physical environment and all current balances. -/
abbrev Law (X J O A : Type) := State X J → A → Option (Change X J O)

def paidFor (s : State X J) (c : Change X J O) : Prop :=
  ∀ j, Funded.clears (c.entries j) (s.cash j - c.protectedCash j)

def post (s : State X J) (c : Change X J O) : State X J :=
  ⟨c.body, fun j => s.cash j + (c.entries j).sum⟩

variable [Fintype J]

def test (s : State X J) (c : Change X J O) : Bool :=
  decide (∀ j, Funded.check (c.entries j) (s.cash j - c.protectedCash j) = true)

theorem testIff (s : State X J) (c : Change X J O) :
    test s c = true ↔ paidFor s c := by
  simp only [test, decide_eq_true_eq, Funded.fromPrice, paidFor]

variable (law : Law X J O A)

def run (s : State X J) (a : A) : Option (O × State X J) := do
  let c ← law s a
  if test s c then some (c.receipt, post s c) else none

theorem runIff (s : State X J) (a : A) (z : O × State X J) :
    run law s a = some z ↔
      ∃ c, law s a = some c ∧ paidFor s c ∧ (c.receipt, post s c) = z := by
  cases l : law s a with
  | none => simp [run, l]
  | some c =>
    by_cases ok : paidFor s c
    · simp [run, l, (testIff ..).mpr ok, ok]
    · have fail := Bool.eq_false_iff.mpr (mt (testIff s c).mp ok)
      simp [run, l, fail, ok]

def process : Process (State X J) A where
  step s a t := ∃ o, run law s a = some (o, t)

/-- The dummy value none is never a branch of an actual transition. -/
def read (s : State X J) (a : A) (_ : State X J) :=
  (run law s a).map Prod.fst

variable (word : R → List A) (goal : State X J → Prop)

/-- A final response requests actual operations. To require a new
decision after reading the effect, use another probe node. -/
def finish (s : State X J) (r : R) :=
  Completes (process law) (fun _ _ _ => True) goal s (word r)

abbrev Tree (A R O : Type) := Plan A R (Option O)

def works {n : Nat} (s : State X J) (p : Tree A R O n) :=
  Works (process law) (fun _ _ _ => True) (read law) (finish law word goal) p s

theorem endpoint {s : State X J} {r : R} (ok : finish law word goal s r) :
    ∃ t, Trace (process law) s (word r) t ∧ goal t :=
  completes_has_actual_endpoint ok

theorem next {n : Nat} (s : State X J) (a : A) (d : Option O → Tree A R O n) :
    works law word goal s (.probe a d) ↔
      ∃ c, law s a = some c ∧ paidFor s c ∧
        works law word goal (post s c) (d (some c.receipt)) := by
  constructor
  · rintro ⟨⟨t, o, e⟩, more⟩
    obtain ⟨c, l, ok, eq⟩ := (runIff ..).mp e
    cases eq
    refine ⟨c, l, ok, ?_⟩
    have pass := (more _ ⟨_,e⟩).2
    simpa only [read, e, Option.map_some] using pass
  · rintro ⟨c, l, ok, more⟩
    have run' := (runIff law s a _).mpr ⟨c, l, ok, rfl⟩
    refine ⟨⟨_, _, run'⟩, ?_⟩
    rintro t ⟨o, h⟩
    cases Option.some.inj (h.symm.trans run')
    exact ⟨trivial, by simpa only [read, run', Option.map_some] using more⟩

/-- This is the existing backwards calculation on the actual successor
belief, with the reserve tests above inside the step relation. -/
theorem ready (n : Nat) (b : State X J → Prop) :
    Ready (process law) (fun _ _ _ => True) (read law) (finish law word goal) n b ↔
    InhabitedBelief b ∧ ∃ p : Tree A R O n, ∀ s, b s → works law word goal s p :=
  readyIff ..

/-- Choose a common first action before any receipt. After seeing only
its receipt, one may use a whole tree. Each conflicting group is computed
on the balances and installed rules that resulted from that very action. -/
theorem handoff [Fintype I] (start : I → State X J) (a : A) (n : Nat) :
    (∃ d : Option O → Tree A R O n, ∀ i, works law word goal (start i) (.probe a d)) ↔
    ∃ c : I → Change X J O,
      (∀ i, law (start i) a = some (c i) ∧ paidFor (start i) (c i)) ∧
      ¬ ∃ (z : Option O) (u : Finset I),
        (∀ i ∈ u, some (c i).receipt = z) ∧
        Minimal (fun i (p : Tree A R O n) => works law word goal (post (start i) (c i)) p) u := by
  have select (c : I → Change X J O) :
      (∃ d : Option O → Tree A R O n,
        ∀ i, works law word goal (post (start i) (c i)) (d (some (c i).receipt))) ↔
      ¬ ∃ (z : Option O) (u : Finset I),
        (∀ i ∈ u, some (c i).receipt = z) ∧
        Minimal (fun i (p : Tree A R O n) => works law word goal (post (start i) (c i)) p) u := by
    simpa only [Dao.Core.Observation.Response.Shared, Finset.mem_univ, true_implies,
      Finset.subset_univ, true_and] using
      Correction.sharedIff Finset.univ (fun i => some (c i).receipt)
        (fun i (p : Tree A R O n) => works law word goal (post (start i) (c i)) p)
  constructor
  · rintro ⟨d, all⟩
    choose c issued paid more using fun i => (next ..).mp (all i)
    exact ⟨c, fun i => ⟨issued i, paid i⟩, (select c).mp ⟨d, more⟩⟩
  · rintro ⟨c, history, no⟩
    obtain ⟨d, more⟩ := (select c).mpr no
    exact ⟨d, fun i => (next ..).mpr ⟨c i, (history i).1, (history i).2, more i⟩⟩

#print axioms testIff
#print axioms runIff
#print axioms endpoint
#print axioms next
#print axioms ready
#print axioms handoff
end Correction.Paid
