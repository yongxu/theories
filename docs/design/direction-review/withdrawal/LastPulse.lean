import SharedHandoff

/-!
The preceding existence statement is per itinerary. Can one reader
recover the old event without being handed the itinerary? Watch just
the last actual outward pulse, without feeding it back into the dynamics.
-/
namespace LastPulse

open EncounterEntry GuidedVisit SharedVisits SupplyTrace
open Dao.Core.LocalRegeneration EncounterTrace
open Retest (Input Mask left both signal)
open ReturnVisit (Joint)
open SharedHandoff (handoff first)
open SharedLamp (line lit)

abbrev View := Joint × Bool

/-- The monitor sees the very same outlet before the joint vote.
Its single bit is overwritten on every contact. -/
def watch : List Call → Joint → Bool → Option View
  | [], y, bit => some (y,bit)
  | v::vs, (st,field), _ => do
    let next ← execStep st (.actuate (ActingNames.event v.source))
    let t := evolve field v.gap
    let receipt := SharedLamp.read t (v.connected && signal next.lastAct) v.other
    watch vs (next,receipt.2) (FixedContact.any (SharedLamp.out t v.other))

theorem same (vs : List Call) (y : Joint) (b : Bool) :
    (watch vs y b).map Prod.fst = (SharedVisits.run vs y).map Prod.snd := by
  induction vs generalizing y b with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨st,s⟩ := y
    rw [watch,SharedVisits.run]
    cases execStep st (.actuate (ActingNames.event v.source)) with
    | none => rfl
    | some u =>
      let t := evolve s v.gap
      let z := SharedLamp.read t (v.connected && signal u.lastAct) v.other
      change (watch vs (u,z.2) (FixedContact.any (SharedLamp.out t v.other))).map Prod.fst =
        (ReturnVisit.extend z.1 (SharedVisits.run vs (u,z.2))).map Prod.snd
      rw [ih]
      simp [ReturnVisit.extend,Function.comp_def]

theorem stepSeen (v : Call) (vs : List Call) {st : ProcState} (ok : able st)
    (time : st.stepsLeft ≠ 0) (p : Bool) (live : Input → Bool) (x : Input) (b : Bool) :
    watch (v::vs) (st,beginAt p live x) b =
      watch vs (pays st v,later p v live x) (live x && v.other) := by
  rw [watch,act ok,if_neg time]
  have echo : signal (Retest.post st true (decide (false ∈ v.source.val))).lastAct = fires v := by
    unfold fires
    cases decide (false ∈ v.source.val) <;> rfl
  have reduce (a : ProcState) (f : ProcState → Option View) : (some a >>= f) = f a := rfl
  have emitted (q y : Bool) : FixedContact.any (FixedContact.pulse q y) = y := by
    cases q <;> cases y <;> rfl
  simp only [reduce,echo,beginAt,SharedLamp.quiet,SharedLamp.contact,
    (SharedLamp.sends x (advance p v.gap) (live x) (permits v) v.other).2,emitted]
  rfl

/-- The ordinary terminal record can be read passively from four
positive sites. No new hit or energy is needed. -/
def now (s : State) : Mask :=
  if register s then left.val else if s 3 || s 4 then Retest.right.val else both.val

def decode (w : View) : Mask :=
  if lit w.1.2 || w.2 then now w.1.2 else recover w.1.2

theorem intact (x : Input) (p live : Bool) : now (line x p live) = x.val := by
  rcases LivingRecord.profiles x with rfl|rfl|rfl <;> cases p <;> rfl

theorem used (x : Input) (p other : Bool) (st : ProcState) :
    decode ((st,worn p x),remains x && other) = x.val := by
  have read : recover (worn p x) = x.val := (witness p x 0).1
  by_cases h : remains x = true
  · rcases LivingRecord.profiles x with rfl|rfl|rfl
    · cases p <;> rfl
    · contradiction
    · contradiction
  · have off : lit (worn p x) = false :=
      (SharedLamp.visible _ _ _).1.trans (Bool.eq_false_iff.mpr h)
    simp [decode,off,Bool.eq_false_iff.mpr h,read]

/-- Neither length, waits, occurrence of a shared draw nor the permission
pattern is an argument of the decoder. -/
theorem unified (vs : List Call) {st : ProcState} (ok : able st)
    (time : vs.length ≤ st.stepsLeft) (can : possible false vs)
    (p : Bool) (x : Input) (b : Bool) :
    (watch vs (st,beginAt p full x) b).map decode = some x.val := by
  induction vs generalizing st p b with
  | nil =>
    simp [watch,decode,beginAt,(SharedLamp.visible _ _ _).1,full,intact]
  | cons v vs ih =>
    rw [List.length_cons] at time
    rw [possible] at can
    have next : able (pays st v) := readyNext ok _
    have length : vs.length ≤ (pays st v).stepsLeft := by
      change vs.length ≤ st.stepsLeft - 1
      omega
    rw [stepSeen v vs ok (by omega), refill p v can.1]
    obtain ⟨_,tail⟩ := can
    cases extra : v.other
    · rw [extra,if_neg (by decide)] at tail
      exact ih next length tail _ _
    · rw [extra,if_pos rfl] at tail
      change vs.length ≤ 1 at tail
      cases vs with
      | nil =>
        simp [watch,decode,beginAt,full,intact]
      | cons u us =>
        simp only [List.length_cons] at length tail
        have empty : us = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst us
        rw [if_pos rfl,stepSeen u [] next (by omega),wear,watch,Option.map_some,used]

#print axioms same
#print axioms stepSeen
#print axioms intact
#print axioms used
#print axioms unified

def monitor (p : AfterLoss.Pair) (r s : Nat) (h phase : Bool) (vs : List Call) (x : Input) :=
  (SharedHandoff.start p r s h phase x).bind (fun y => watch vs y false)

theorem unchanged (p : AfterLoss.Pair) (r s : Nat) (h phase : Bool) (vs : List Call) (x : Input) :
    (monitor p r s h phase vs x).map Prod.fst =
      (SharedHandoff.episode p r s h phase vs x).map Prod.snd := by
  rw [monitor,SharedHandoff.episode,SharedHandoff.entry]
  exact same vs _ false

theorem reads (p : AfterLoss.Pair) (r s : Nat) (h phase : Bool) (vs : List Call)
    (ok : handoff false p r s h phase vs) (x : Input) :
    (monitor p r s h phase vs x).map decode = some x.val := by
  obtain ⟨can,_,time⟩ := (SharedHandoff.threshold false p r s h phase vs).mp ok
  rw [monitor, SharedHandoff.entry]
  apply unified vs (readyAfter p r s h) _ can
  change vs.length ≤ s + 1
  omega

/-- Both agendas ask the other outlet on the last visit. Its request
is identical. Only one of the two lines can actually meet it then. -/
def agenda (early : Bool) := [first early,first true]
def sample (early : Bool) (x : Input) := monitor .zeroTwo 6 5 false false (agenda early) x

theorem paid (early : Bool) : handoff false .zeroTwo 6 5 false false (agenda early) := by
  rw [SharedHandoff.threshold]
  cases early <;> simp [agenda,possible,first,permits,fires,amount,slack,LaterNotice.trialBill,left]

theorem collision : ∃ z : Joint,
    sample true Retest.right = some (z,false) ∧ sample false both = some (z,true) := by
  let st := KeptAfterLoss.cut true (ActingNames.common .zeroTwo 6 5 false)
  have ok : able st := readyAfter .zeroTwo 6 5 false
  have time : st.stepsLeft ≠ 0 := by change 6 ≠ 0; decide
  have on (b) : permits (first b) = true := rfl
  have advanceOne (b : Bool) (x : Input) :
      sample b x = some ((pays (pays st (first b)) (first true),
        later false (first true) (if b then remains else full) x),
        (if b then remains else full) x && true) := by
    have next : able (pays st (first b)) := readyNext ok _
    have timely : (pays st (first b)).stepsLeft ≠ 0 := by change 5 ≠ 0; decide
    rw [sample,monitor,SharedHandoff.entry]
    change watch [first b, first true] (st,beginAt true full x) false = _
    rw [stepSeen _ _ ok time,refill _ _ (on b),stepSeen _ _ next timely,watch]
    rfl
  rw [advanceOne,advanceOne,if_pos rfl,if_neg (by decide),wear,refill _ _ (on true)]
  exact ⟨_,rfl,rfl⟩

theorem necessary : ¬ ∃ d : Joint → Mask, ∀ (b : Bool) (x : Input),
    (sample b x).map (fun w => d w.1) = some x.val := by
  obtain ⟨z,e,f⟩ := collision
  rintro ⟨d,good⟩
  have a := good true Retest.right
  have c := good false both
  rw [e] at a
  rw [f] at c
  exact (by decide : Retest.right.val ≠ both.val) (Option.some.inj (a.symm.trans c))

#print axioms unchanged
#print axioms reads
#print axioms paid
#print axioms collision
#print axioms necessary

end LastPulse
