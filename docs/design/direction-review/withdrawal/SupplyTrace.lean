import SharedVisits

/-!
A joint draw destroys the supply for some pasts but not others. The
difference becomes evidence even after the ordinary record has changed.
-/
namespace SupplyTrace

open EncounterEntry PendingEntry GuidedVisit SharedVisits
open Dao.Core.LocalRegeneration EncounterTrace
open Retest (Input Mask left both)
open SharedLamp (line fade lit)

def full (_ : Input) := true
def remains (x : Input) := !decide (true ∈ x.val)
def worn (p : Bool) (x : Input) := line (fade x) p (remains x)

theorem loss (p : Bool) (v : Call) (off : permits v = false) :
    later p v full left = later p v full both := by
  simp only [later,off,SharedLamp.keep,SharedLamp.wants]
  rfl

theorem refill (p : Bool) (v : Call) (on : permits v = true) :
    later p v full = beginAt (turn p v) (if v.other then remains else full) := by
  funext x
  simp only [later,full,beginAt,SharedLamp.keep,SharedLamp.wants,on]
  cases h : v.other
  · simp [full]
  · rcases LivingRecord.profiles x with rfl|rfl|rfl <;> rfl

theorem wear (p : Bool) (v : Call) :
    later p v remains = worn (turn p v) := by
  funext x
  unfold later worn SharedLamp.keep SharedLamp.wants
  rcases LivingRecord.profiles x with rfl|rfl|rfl <;>
    cases permits v <;> cases v.other <;> rfl

/-- The new terminal reader needs no extra contact. It reads just the
two sites of the left outlet and the two sites of the old register. -/
def recover (s : State) : Mask :=
  if lit s then left.val else if register s then both.val else Retest.right.val

theorem witness (p : Bool) (x : Input) (wait : Nat) :
    recover (evolve (worn p x) wait) = x.val ∧
      last (evolve (worn p x) wait) = (fade x).val := by
  rw [worn,SharedLamp.quiet,localRead]
  refine ⟨?_,rfl⟩
  unfold recover
  rw [(SharedLamp.visible _ _ _).1,(SharedLamp.visible _ _ _).2]
  rcases LivingRecord.profiles x with rfl|rfl|rfl <;> rfl

private theorem erased (plain : Bool) (vs : List Call) (st : ProcState) (s : Input → State)
    (lost : s left = s both) : ¬ works plain vs st s := by
  rintro ⟨z,inj,all⟩
  have eq : run vs (st,s left) = run vs (st,s both) := by rw [lost]
  have a := (all left).1
  have b := (all both).1
  have bad := inj (congrArg Prod.snd (Option.some.inj (a.symm.trans (eq.trans b))))
  exact (by decide : left.val ≠ both.val) (congrArg Subtype.val bad)

theorem exhausted (plain : Bool) (vs : List Call) {st : ProcState} (ok : able st)
    (p : Bool) :
    works plain vs st (worn p) ↔ plain = false ∧ vs = [] ∧ enough vs st := by
  cases vs with
  | nil =>
    rw [stop plain ok]
    have inj : Function.Injective (worn p) := by
      intro x y eq
      have ans (u) : recover (worn p u) = u.val := (witness p u 0).1
      exact Subtype.ext ((ans x).symm.trans ((congrArg recover eq).trans (ans y)))
    have read : (plain = true → ∀ x, last (worn p x) = x.val) ↔ plain = false := by
      constructor
      · intro h
        by_contra ne
        have bad : left.val = both.val :=
          ((witness p both 0).2.symm.trans (h (by cases plain <;> simp_all) both))
        exact (by decide : left.val ≠ both.val) bad
      · intro no yes
        exact Bool.noConfusion (no.symm.trans yes)
    rw [and_iff_right inj,read,and_iff_right rfl]
  | cons v vs =>
    simp only [reduceCtorEq, false_and, and_false, iff_false]
    rintro ⟨z,_,all⟩
    have bad : run (v::vs) (st,beginAt p (fun _ => false) left) =
        some (List.replicate (v::vs).length both.val,z both) := (all both).1
    rw [front v vs ok] at bad
    split at bad
    · contradiction
    · rw [List.length_cons,List.replicate_succ] at bad
      generalize run vs _ = out at bad
      rcases out with _|⟨ms,u⟩
      · contradiction
      · have wrong : left.val = both.val :=
          (List.cons.inj (congrArg Prod.fst (Option.some.inj bad))).1
        exact (by decide : left.val ≠ both.val) wrong

def slack (plain : Bool) : Nat := if plain then 0 else 1

theorem shared (plain : Bool) (vs : List Call) {st : ProcState} (ok : able st) (p : Bool) :
    works plain vs st (beginAt p remains) ↔ vs.length ≤ slack plain ∧ enough vs st := by
  cases vs with
  | nil =>
    rw [memory plain ok, List.length_nil, and_iff_right (Nat.zero_le _)]
  | cons v vs =>
    have next : able (pays st v) := readyNext ok _
    rw [peel plain v vs ok,wear,exhausted plain vs next,charged]
    have lim : (v :: vs).length ≤ slack plain ↔ plain = false ∧ vs = [] := by
      cases plain <;> simp [slack]
    rw [lim]
    tauto

/-- With a joint draw the first remaining contact has a good report but
uses up the record. The ordinary terminal test cannot tolerate even that
one contact. Without a joint draw, continue from the next actual field. -/
def possible (plain : Bool) : List Call → Prop
  | [] => True
  | v::vs => permits v = true ∧
      if v.other then vs.length ≤ slack plain else possible plain vs

theorem criterion (plain : Bool) (vs : List Call) {st : ProcState} (ok : able st)
    (p : Bool) :
    works plain vs st (beginAt p full) ↔ possible plain vs ∧ enough vs st := by
  induction vs generalizing st p with
  | nil => rw [memory plain ok, possible, true_and]
  | cons v vs ih =>
    rw [peel plain v vs ok,possible,charged]
    cases e : permits v
    · have no := erased plain vs (pays st v) _ (loss p v e)
      simp only [no,and_false,Bool.false_eq_true,false_and]
    · rw [refill p v e]
      have next : able (pays st v) := readyNext ok _
      cases v.other
      · simp only [Bool.false_eq_true,↓reduceIte, true_and, ih next]
        tauto
      · simp only [↓reduceIte,true_and,shared plain vs next]
        tauto

#print axioms loss
#print axioms refill
#print axioms wear
#print axioms witness
#print axioms exhausted
#print axioms shared
#print axioms criterion

end SupplyTrace
