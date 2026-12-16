import FromTheMissToTheCaller

/-! A miss can only be used if someone is allowed to sense it. Compute it at the present operand, and deliver the bit at actual contacts. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Shared
open Composite Finset Several Four Four.Local Roles
set_option maxRecDepth 4096

namespace Pending

/-- All sites start clear. On a hit the two operands share a bit
using the same comparison at every contact. A new product starts
clear. On a miss only the present right site senses it. -/
def states (t : State M) (clear : M → Bool) : Script M → M → Bool
  | [] => clear
  | (x,y) :: L =>
    let update := if enabled t x y then
      fun z => if z = x*y then true else
        (InTime.Spread.compareAt (x,y)).apply clear z
    else
      fun z => if z = y ∧ y ∈ t then false else clear z
    states (step t x y) update L

def noticed (s : State M) (i : M) (L : Script M) := !states s (fun _ => true) L i

theorem atTheMiss (j : Bool) :
    noticed source g (before j) = j ∧
    (∀ x ∈ now j, noticed source x (before j) = true → x = g) := by
  cases j <;> decide

def afterMessage (j : Bool) (x : M) :=
  noticed source x (before j ++ [tell,tell])

def upon (j : Bool) (x : M) :=
  live (written (now j) (marks j) [tell,tell] x) && afterMessage j x

theorem heard (j : Bool) : afterMessage j (key 4) = j := by
  cases j <;> decide

theorem speaks (j : Bool) (x : M) (old : x ∈ now j) :
    upon j x = true ↔ x = key 4 ∧ j = true := by
  have eq : written (now j) (marks j) [tell,tell] = marks j :=
    (whatItCosts j).2.2.2.2.2.2
  rw [upon,eq,Bool.and_eq_true]
  constructor
  · rintro ⟨on,bit⟩
    have e := actualName (readyHere j) (k := x) ⟨old,on⟩
    rw [e,heard] at bit
    exact ⟨e,bit⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨(available true).2,heard true⟩

/-- Both worlds make the same two calls. The bit, rather than
the decision to schedule those calls, makes the difference. -/
theorem mechanism :
    Readiness.Works present upon fitNow needed (fun b => b = true) := by
  refine ⟨fun j x h on => (canNow _ _).mpr ((speaks j x h).mp on),?_,?_⟩
  · intro j x y hx hy ox oy
    exact ((speaks j x hx).mp ox).1.trans ((speaks j y hy).mp oy).1.symm
  intro j due
  have req := (needIff j).mp due
  exact ⟨key 4,(available j).1,(speaks j _ (available j).1).mpr ⟨rfl,req⟩⟩

/-- A contrasting protocol for a participant with more memory and
authority. It remembers the actual missed left operand. On re-creation
the product loses this record. -/
def misses (t : State M) (memory : M → Option M) : Script M → M → Option M
  | [] => memory
  | (x,y) :: L =>
    let m := if enabled t x y then
      fun i => if i = x*y then none else memory i
    else
      fun i => if i = y ∧ y ∈ t then some x else memory i
    misses (step t x y) m L

def answerAt (j : Bool) (x : M) :=
  (misses source (fun _ => none) (before j) x).map fun t => (t,x)

theorem atSource (j : Bool) :
    let t := now j
    let L := (answerAt j g).toList ++ remaining j
    (∀ x ∈ t, answerAt j x = if x = g ∧ j then some (b,g) else none) ∧
    L = [(b,g)] ∧ enabled t b g ∧ run t L = insert u t := by
  cases j <;> decide

open SignedChoices EvidenceClosure ConcernTransfer in
/-- Fixed families of ends on the same choices. -/
def admits {Z : Type*} (label : Bool × Bool → Z) (trial : Concern.History (Bool × Bool)) :=
  EvidenceClosure.Fits (fun _ => True) (Hits (outcome label))
    (positive (menu trial) (pick trial)) (negative (pick trial) (reject trial))

theorem labelIff {Z : Type*} (label : Bool × Bool → Z) (trial : Concern.History (Bool × Bool)) :
    admits label trial ↔ Concern.Fits label trial :=
  (ConcernTransfer.fits label trial).symm

/-- Only if the foregone action is genuinely ruled out on at
least one trial can this refute all fixed goals on action names.
The successful actions produced *here* still admit fixed goals on
their eventual material results. -/
theorem afterSeeing (strict : Bool → Prop) (excluded : ∃ j, strict j) :
    let act := fun j => upon j (key 4)
    let trials := Concern.Comparisons.log act strict
    (∀ j, met j (act j)) ∧ ¬admits Prod.snd trials ∧
      admits (fun pair => after pair.1 pair.2) trials := by
  have actual : ∀ j, upon j (key 4) = j := by
    intro j
    apply Bool.eq_iff_iff.mpr
    rw [speaks j _ (available j).1]
    exact and_iff_right rfl
  let pick := fun j => upon j (key 4)
  have different : pick false ≠ pick true := by
    simp only [pick,actual]
    exact Bool.false_ne_true
  have byCommand : ¬ Concern.Fits Prod.snd (Concern.Comparisons.log pick strict) :=
    fun h => different ((Concern.Pending.byCommand pick strict excluded).mp h)
  have byResult : Concern.Fits Concern.Pending.outcome (Concern.Comparisons.log pick strict) :=
    (Concern.Pending.byConsequence pick strict excluded).mpr different
  have eq : (fun pair : Bool × Bool => after pair.1 pair.2) = Concern.Pending.outcome :=
    funext fun ⟨a,b⟩ => inTheSameTrial a b
  dsimp only
  rw [eq,labelIff,labelIff]
  exact ⟨fun j => (mustAct ..).mpr (actual j),byCommand,byResult⟩

end Pending

end JointDecision.Attempts.Futures.Handoff.Shared
