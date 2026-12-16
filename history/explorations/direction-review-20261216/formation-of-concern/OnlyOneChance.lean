import TwoReceipts

/- Can a participant find out what would have been lost? One actual
    three-day trial has no reset. Both receipts are fully observable.
    A second trial below explicitly borrows a restored, unchanged shop. -/
set_option autoImplicit false
namespace OrbitAudit.Stock.Dates.Receipts
open Inquiry Day Item

def history (p : Pick Day Item) (r : Rule) := run (shop r) p 3 first []

def offeredY : Log Day Item → Bool
  | _::_::(_,l,_)::_ => decide (y ∈ l)
  | _ => false

def answer (p : Pick Day Item) (r : Rule) : Bool :=
  if (p first [x]).isSome then !r.needsPresent
  else if (p (second false) [x]).isSome then true
  else !r.needsUse

private theorem onX {p : Pick Day Item} (ok : mayWait p) (s : Day) :
    p s [x] = none ∨ p s [x] = some x := by
  cases e : p s [x] with
  | none => exact .inl rfl
  | some a =>
    have hx : a = x := by simpa using ok _ _ _ e
    exact .inr (congrArg some hx)

private theorem onEmpty {p : Pick Day Item} (ok : mayWait p) (s : Day) :
    p s [] = none := by
  cases e : p s [] with
  | none => rfl
  | some a => exact False.elim (List.not_mem_nil (ok _ _ _ e))

/-- The first two states encode the whole decision history so far.
    At the third occasion the menu itself, before any action, suffices. -/
theorem reads {p : Pick Day Item} (ok : mayWait p) (r : Rule) :
    offeredY (history p r) = answer p r := by
  rcases onX ok first with e | e
  · rcases onX ok (second false) with f | f
    all_goals
      simp [offeredY,history,answer,run,free,shop,transition,e,f,issue]
  · have f := onEmpty ok (second true)
    simp [offeredY,history,answer,run,free,shop,transition,e,f,issue]

theorem allReadings {p : Pick Day Item} (ok : mayWait p) (r t : Rule) :
    history p r = history p t ↔ answer p r = answer p t := by
  constructor
  · intro e
    rw [← reads ok,← reads ok,e]
  · intro h
    rcases onX ok first with e | e
    · rcases onX ok (second false) with f | f
      all_goals
        simp [answer,e,f] at h
        simp [history,run,free,shop,transition,e,f,issue,h]
    · have f := onEmpty ok (second true)
      simp [answer,e] at h
      simp [history,run,free,shop,transition,e,f,issue,h]

def explainable (r : Rule) := ∃ u, sole r u

theorem cannotDecide {p : Pick Day Item} (ok : mayWait p) :
    ∃ r t, history p r = history p t ∧ explainable r ∧ ¬ explainable t := by
  cases e : (p first [x]).isSome
  · refine ⟨⟨true,false⟩,⟨false,false⟩,(allReadings ok _ _).mpr ?_,?_,?_⟩ <;>
      simp [answer,e,explainable,possible_iff]
  · refine ⟨⟨false,true⟩,⟨false,false⟩,(allReadings ok _ _).mpr ?_,?_,?_⟩ <;>
      simp [answer,e,explainable,possible_iff]

/-- The silence is stronger if the last opportunity must remain open.
    Legal trials that never put it at risk have identical histories in
    every shop, even if all internal receipt states are readable. -/
theorem safeIsSilent {p : Pick Day Item} (ok : mayWait p)
    (safe : ∀ r, offeredY (history p r) = true) (r t : Rule) :
    history p r = history p t :=
  (allReadings ok _ _).mpr ((reads ok r).symm.trans
    ((safe r).trans ((safe t).symm.trans (reads ok t))))

def tryEarly : Pick Day Item := fun day l => if day = first then l.head? else none
def doNothing : Pick Day Item := fun _ _ => none

theorem tryLegal : mayWait tryEarly ∧ mayWait doNothing := by
  constructor
  · intro s l z h
    unfold tryEarly at h
    split at h
    · cases l with
      | nil => contradiction
      | cons a l => exact List.mem_cons.mpr (.inl (Option.some.inj h).symm)
    · contradiction
  · intro _ _ _ h; contradiction

/-- Actual menus of two trials on the same law, each starting from scratch. -/
def recover (r : Rule) : Rule :=
  ⟨!offeredY (history tryEarly r),!offeredY (history doNothing r)⟩

theorem twoEnough (r : Rule) : recover r = r := by
  rw [recover,reads tryLegal.1,reads tryLegal.2]
  simp [answer,tryEarly,doNothing]

theorem opposite :
    (∀ u, sole ⟨true,false⟩ u → u none < u (some x)) ∧
    (∀ u, sole ⟨false,true⟩ u → u (some x) < u none) ∧
    sole ⟨true,false⟩ (pay 1 2 4) ∧ sole ⟨false,true⟩ (pay 1 0 4) := by
  simp [compareAll,pay]
  all_goals grind

#print axioms cannotDecide
#print axioms safeIsSilent
#print axioms twoEnough
#print axioms opposite
end OrbitAudit.Stock.Dates.Receipts
