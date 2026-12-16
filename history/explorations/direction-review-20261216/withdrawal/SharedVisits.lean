import SharedLamp
import RepeatedRead

/-!
An encounter takes one real controller action. It may also have a second
claim on the same line. All earlier answers leave the system. At the end
we ask both for a recoverable record and for a complete fourth correction.
-/
namespace SharedVisits

open EncounterEntry PendingEntry ActingNames LaterNotice GuidedVisit
open Dao.Core.LocalRegeneration EncounterTrace
open ReturnVisit (Joint Outcome extend)
open Retest (Input Mask left both signal post)
open SharedLamp (line)

structure Call extends ReturnVisit.Visit where
  other : Bool

def fires (v : Call) := decide (false ∈ v.source.val)
def permits (v : Call) := v.connected && fires v
def pays (st : ProcState) (v : Call) := post st true (fires v)
def amount : List Call → Nat
  | [] => 0
  | v::vs => (if fires v then 1 else 6) + amount vs

def run : List Call → Joint → Outcome
  | [], y => some ([], y)
  | v::vs, (st,field) => do
    let next ← execStep st (.actuate (event v.source))
    let receipt := SharedLamp.read (evolve field v.gap)
      (v.connected && signal next.lastAct) v.other
    extend receipt.1 (run vs (next, receipt.2))

/-- The ordinary local test, without using the state of the supply. -/
def last (s : State) := LivingRecord.message (register s) (register (hit s))

theorem localRead (x : Input) (p live : Bool) : last (line x p live) = x.val := by
  have same : last (line x p live) = (LivingRecord.touch (LivingRecord.shape x p) false).1 := by
    unfold last LivingRecord.touch
    -- Only 1, 2 and their four neighbours enter the two observations.
    rfl
  exact same.trans (LivingRecord.last x p false)

def delivered (plain : Bool) (n : Nat) (f : Input → Outcome) :=
  ∃ z : Input → Joint, Function.Injective z ∧ ∀ x,
    f x = some (List.replicate n x.val, z x) ∧
    (plain = true → last (z x).2 = x.val) ∧ Together (z x).1 fourth

def works (plain : Bool) (vs : List Call) (st : ProcState) (s : Input → State) :=
  delivered plain vs.length fun x => run vs (st,s x)

def enough (vs : List Call) (st : ProcState) :=
  9 + amount vs ≤ st.reserve ∧ 4 + vs.length ≤ st.stepsLeft

theorem charged (v : Call) (vs : List Call) (st : ProcState) :
    enough (v::vs) st ↔ st.stepsLeft ≠ 0 ∧ enough vs (pays st v) := by
  have time : (pays st v).stepsLeft = st.stepsLeft - 1 := rfl
  have money : (pays st v).reserve = st.reserve - (if fires v then 1 else 6) := by
    unfold pays
    cases fires v <;> rfl
  rw [enough,enough,amount,List.length_cons,time,money]
  split <;> omega

def beginAt (p : Bool) (live : Input → Bool) (x : Input) := line x p (live x)
def turn (p : Bool) (v : Call) := !(advance p v.gap)
def later (p : Bool) (v : Call) (live : Input → Bool) (x : Input) :=
  line (if live x && permits v then x else SharedLamp.fade x)
    (turn p v) (SharedLamp.keep x (permits v) v.other (live x))

theorem front (v : Call) (vs : List Call) {st : ProcState} (ok : able st)
    (p : Bool) (live : Input → Bool) (x : Input) :
    run (v::vs) (st,beginAt p live x) =
      if st.stepsLeft = 0 then none
      else extend x.val (run vs (pays st v,later p v live x)) := by
  rw [run,act ok]
  have echo : signal (post st true (decide (false ∈ v.source.val))).lastAct =
      fires v := by
    unfold fires
    cases decide (false ∈ v.source.val) <;> rfl
  split
  · rfl
  · have reduce (a : ProcState) (f : ProcState → Outcome) : (some a >>= f) = f a := rfl
    simp only [reduce,echo,beginAt,SharedLamp.quiet,SharedLamp.contact]
    rfl

private theorem extendEq (x : Mask) (o : Outcome) (ms : List Mask) (z : Joint) :
    extend x o = some (x :: ms, z) ↔ o = some (ms, z) := by
  rcases o with _ | ⟨a,b⟩ <;> simp [extend]

theorem peel (plain : Bool) (v : Call) (vs : List Call) {st : ProcState}
    (ok : able st) (p : Bool) (live : Input → Bool) :
    works plain (v::vs) st (beginAt p live) ↔
      st.stepsLeft ≠ 0 ∧ works plain vs (pays st v) (later p v live) := by
  by_cases time : st.stepsLeft = 0
  · simp only [time, ne_eq, not_true_eq_false, false_and, iff_false]
    rintro ⟨z,_,all⟩
    have h := (all left).1
    simp only [front v vs ok, if_pos time, reduceCtorEq] at h
  rw [and_iff_right time]
  simp only [works,delivered,List.length_cons,List.replicate_succ,
    front v vs ok, if_neg time, extendEq]

theorem stop (plain : Bool) {st : ProcState} (ok : able st) (s : Input → State) :
    works plain [] st s ↔
      Function.Injective s ∧ (plain = true → ∀ x, last (s x) = x.val) ∧ enough [] st := by
  have room : Together st fourth ↔ enough [] st := by
    simpa [enough,amount] using RepeatedRead.endAtFourth ok
  constructor
  · rintro ⟨z,inj,all⟩
    have eq (x) : (st,s x) = z x := congrArg Prod.snd (Option.some.inj (all x).1)
    refine ⟨fun x y h => inj (by rw [← eq x, ← eq y,h]), ?_, ?_⟩
    · intro yes x
      exact (congrArg (fun t : Joint => last t.2) (eq x)).trans ((all x).2.1 yes)
    · have h := (all left).2.2
      rw [← eq left] at h
      exact room.mp h
  · rintro ⟨inj,read,yes⟩
    exact ⟨fun x => (st,s x), fun _ _ h => inj (congrArg Prod.snd h),
      fun x => ⟨rfl,fun e => read e x,room.mpr yes⟩⟩

theorem memory (plain : Bool) {st : ProcState} (ok : able st) (p : Bool)
    (live : Input → Bool) : works plain [] st (beginAt p live) ↔ enough [] st := by
  have seen (x) : last (beginAt p live x) = x.val := localRead ..
  have inj : Function.Injective (beginAt p live) := fun x y eq =>
    Subtype.ext ((seen x).symm.trans ((congrArg last eq).trans (seen y)))
  rw [stop plain ok, and_iff_right inj, and_iff_right (fun _ => seen)]

#print axioms localRead
#print axioms charged
#print axioms front
#print axioms peel
#print axioms stop
#print axioms memory

end SharedVisits
