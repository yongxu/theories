import LivingRecord

/-!
A coupling to the archived processor. Each visitor brings a further
dangerous input. During this very actuation the visitor consults the
line. If a protection pulse is returned, one missing light can be replaced
before the next tick. Silent line ticks need no processor operation.

The returned pulse and the two local readouts are an explicit interface,
not a consequence of energy conservation in the archived model.
-/

namespace ReturnVisit

open EncounterEntry PendingEntry LaterNotice ActingNames EncounterTrace
open Dao.Core.LocalRegeneration LivingRecord
open Retest (Input Mask left both signal post)

structure Visit where
  gap : Nat
  source : Input
  connected : Bool

abbrev Joint := ProcState × State
abbrev Outcome := Option (List Mask × Joint)

def extend (msg : Mask) (rest : Outcome) : Outcome :=
  rest.map fun z => (msg :: z.1, z.2)

/-- Only the processor and line are passed forward. The list records
outputs to the outside, not another input to the following visitor. -/
def go : List Visit → Joint → Outcome
  | [], y => some ([], y)
  | v :: vs, (st, book) => do
      let z ← execStep st (.actuate (event v.source))
      let receipt := touch (evolve book v.gap) (v.connected && signal z.lastAct)
      extend receipt.1 (go vs (z, receipt.2))

def preserves (n : Nat) (run : Input → Outcome) : Prop :=
  ∃ read : Joint → Mask, ∀ x : Input, ∃ z : Joint,
    run x = some (List.replicate n x.val, z) ∧ read z = x.val ∧ Together z.1 fourth

def starts (st : ProcState) (p : Bool) (vs : List Visit) (x : Input) :=
  go vs (st, shape x p)

def passes (st : ProcState) (v : Visit) :=
  matchesInstalled st.installed (event v.source)

def returns (st : ProcState) (v : Visit) := v.connected && passes st v

private theorem stepCharge (st : ProcState) (v : Visit) :
    execStep st (.actuate (event v.source)) =
      if st.stepsLeft = 0 then none else some (post st true (passes st v)) := by
  have read : publicRead (event v.source) = true := rfl
  unfold execStep
  cases t : st.stepsLeft
  · rfl
  · simp only [policyAct, read, passes]
    cases matchesInstalled st.installed (event v.source) <;>
      simp [post, t, actDraw, Retest.draw, Retest.miss, natLeBool, event]

private theorem headVisit (st : ProcState) (p : Bool) (v : Visit) (vs : List Visit)
    (x : Input) (time : st.stepsLeft ≠ 0) :
    starts st p (v :: vs) x =
      extend x.val (go vs (post st true (passes st v),
        (touch (shape x (EncounterTrace.advance p v.gap)) (returns st v)).2)) := by
  rw [starts, go, stepCharge, if_neg time]
  have echo : signal (post st true (passes st v)).lastAct = passes st v := by
    cases passes st v <;> rfl
  simp [quiet, echo, LivingRecord.last, returns]

/-- A broken return loses the distinction even if every future reader
may inspect the *entire* final line and processor. -/
theorem lost (st : ProcState) (p : Bool) (v : Visit) (vs : List Visit)
    (off : returns st v = false) :
    (starts st p (v :: vs) left).map Prod.snd =
    (starts st p (v :: vs) both).map Prod.snd := by
  by_cases time : st.stepsLeft = 0
  · simp [starts, go, stepCharge, time]
  rw [headVisit st p v vs left time, headVisit st p v vs both time, off, collapse]
  simp [extend, Function.comp_def]

private theorem separates {n : Nat} {run : Input → Outcome} (ok : preserves n run) :
    (run left).map Prod.snd ≠ (run both).map Prod.snd := by
  obtain ⟨read, good⟩ := ok
  obtain ⟨u, l, a, _⟩ := good left
  obtain ⟨v, r, b, _⟩ := good both
  rw [l, r]
  intro eq
  have same : u = v := Option.some.inj eq
  exact (by decide : left.val ≠ both.val) (a.symm.trans ((congrArg read same).trans b))

private theorem extendIff (x : Mask) (o : Outcome) (ms : List Mask) (z : Joint) :
    extend x o = some (x :: ms, z) ↔ o = some (ms, z) := by
  rcases o with _ | ⟨a,b⟩ <;> simp [extend]

private theorem oneMore (st : ProcState) (p : Bool) (v : Visit) (vs : List Visit) :
    preserves (v :: vs).length (starts st p (v :: vs)) ↔
      returns st v = true ∧ st.stepsLeft ≠ 0 ∧
      preserves vs.length (starts (post st true true) (!(EncounterTrace.advance p v.gap)) vs) := by
  by_cases on : returns st v = true
  · by_cases time : st.stepsLeft = 0
    · simp only [time, ne_eq, not_true_eq_false, false_and, and_false, iff_false]
      intro ok
      apply separates ok
      simp [starts, go, stepCharge, time]
    have yes : passes st v = true := (Bool.and_eq_true _ _).mp on |>.2
    simp only [on, time, ne_eq, not_false_eq_true, true_and]
    unfold preserves
    apply exists_congr
    intro read
    apply forall_congr'
    intro x
    apply exists_congr
    intro z
    rw [headVisit _ _ _ _ _ time, on, again, yes, List.length_cons,
        List.replicate_succ, extendIff]
    rfl
  · have no := Bool.eq_false_iff.mpr on
    exact iff_of_false (fun ok => separates ok (lost st p v vs no)) (fun h => on h.1)

private theorem initial (st : ProcState) (p : Bool) :
    preserves 0 (starts st p []) ↔ Together st fourth := by
  constructor
  · rintro ⟨_, good⟩
    obtain ⟨z, run, _, ok⟩ := good left
    have eq : (st, shape left p) = z := congrArg Prod.snd (Option.some.inj run)
    subst z
    exact ok
  · intro ok
    exact ⟨fun z => (touch z.2 false).1, fun x =>
      ⟨(st, shape x p), rfl, LivingRecord.last x p false, ok⟩⟩

/-- No bound on the number of visitors, their waiting times, or their
order. The threshold applies to this coupling, with no outside copies. -/
theorem criterion (vs : List Visit) (st : ProcState) (p : Bool)
    (empty : st.queue = []) (clear : st.pending = none) :
    preserves vs.length (starts st p vs) ↔
    (∀ v ∈ vs, returns st v = true) ∧
      9 + vs.length ≤ st.reserve ∧ 4 + vs.length ≤ st.stepsLeft := by
  induction vs generalizing st p with
  | nil =>
    have ok : ∀ a ∈ st.queue ++ [fourth], verifyPasses canonicalObserver a = true := by
      rw [empty, List.nil_append]
      intro a eq
      rw [List.mem_singleton] at eq
      subst a
      rfl
    rw [List.length_nil, initial, togetherIff st fourth rfl ok]
    simp [Fits, need, waiting, empty, clear, queueCap, reserveFloor]
  | cons v vs ih =>
    rw [oneMore, ih (post st true true) _ empty clear, List.length_cons, List.forall_mem_cons]
    have same : returns (post st true true) = returns st := rfl
    rw [same]
    have money : (post st true true).reserve = st.reserve - 1 := rfl
    have time : (post st true true).stepsLeft = st.stepsLeft - 1 := rfl
    rw [money, time]
    constructor
    · rintro ⟨a, _, b, c, d⟩
      exact ⟨⟨a, b⟩, by omega, by omega⟩
    · rintro ⟨⟨a,b⟩, c, d⟩
      exact ⟨a, by omega, b, by omega, by omega⟩

/-- Once the condition holds, no search or episode-specific decoder is
needed. Even after a further quiet wait the same local test works. The
final extra read is destructive and promises no subsequent maintenance. -/
def readLast (lag : Nat) (z : Joint) := (touch (evolve z.2 lag) false).1

theorem localRead (vs : List Visit) (st : ProcState) (p : Bool) (lag : Nat)
    (input : Input) (on : ∀ v ∈ vs, returns st v = true) (enough : vs.length ≤ st.stepsLeft) :
    ∃ z, starts st p vs input = some (List.replicate vs.length input.val, z) ∧
         readLast lag z = input.val := by
  induction vs generalizing st p with
  | nil =>
    refine ⟨(st,shape input p), rfl, ?_⟩
    simp only [readLast, quiet, LivingRecord.last]
  | cons v vs ih =>
    obtain ⟨power, rest⟩ := List.forall_mem_cons.mp on
    have yes := ((Bool.and_eq_true _ _).mp power).2
    rw [List.length_cons] at enough
    have left : vs.length ≤ (post st true true).stepsLeft := by
      change vs.length ≤ st.stepsLeft - 1
      omega
    obtain ⟨z, run, reads⟩ := ih (post st true true) (!(EncounterTrace.advance p v.gap)) rest left
    refine ⟨z, ?_, reads⟩
    rw [headVisit st p v vs input (by omega), power, again, yes,
        List.length_cons, List.replicate_succ, extendIff]
    exact run

#print axioms localRead
#print axioms lost
#print axioms criterion

end ReturnVisit
