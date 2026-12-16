import WhichInput

/-! All three replies may agree on conflicting histories. Keeping
one input of the first call can suffice, in combination with an
actual future action. The log is not the initial-state oracle. -/
set_option autoImplicit false
namespace InTime.Arrivals.Later
open Composite Finset JointDecision.Hidden JointDecision.Attempts
open JointDecision.Hidden.Delivery Missing Spread
noncomputable section
universe u
variable {G : Type u} [Group G] [DecidableEq G] {d : Two G} {p q : Past}
    {I V : Type} [Fintype I] [DecidableEq V]

def canChoose (d : Two G) (p q : Past) (old : Bool) (n f : ℕ) (see : Route → I → V) :=
  possible see (Spread.upTo f) fun w tree => finish (delivered d p q w) n tree =
    want d powers p q (result old w)

def canKeep (d : Two G) (p q : Past) (old : Bool) (n f : ℕ) (see : Route → I → V) :=
  possible see (Spread.upTo f) fun w tree => leavesOnly d.a (delivered d p q w)
    (want d powers p q (result old w)) n tree

def separatesPast (see : Route → I → V) (f : ℕ) :=
  ∀ w v, carries w = carries v → w.earlier ≠ v.earlier →
    f < (changed (see w) (see v)).card

theorem agreeSide (w v : Route) (h : carries w = carries v)
    (diff : w.earlier ≠ v.earlier) : w.first ≠ v.first := by
  obtain ⟨a,b⟩ := w
  obtain ⟨c,e⟩ := v
  cases a <;> cases b <;> cases c <;> cases e <;> simp_all [carries]

variable (fr : d.Free) (ne : p ≠ q)
include fr ne

theorem allRoutes (old : Bool) (n f : ℕ) (see : Route → I → V) :
    (canChoose d p q old n f see ↔ 2 ≤ n ∧ separatesPast see f) ∧
    (canKeep d p q old n f see ↔ 2 ≤ n ∧ separatesPast see f) := by
  have stages := exactLoss fr (show p.val ≠ q.val from fun e => ne (Subtype.ext e))
    p.property q.property (spacedPair ne) carries (result old) see n f
  have flow : delivered d p q = fun w => givenStock d powers p q (carries w) :=
    funext fun w => (outcome fr ne w).1
  have read (w v : Route) : result old w ≠ result old v ↔ w.earlier ≠ v.earlier := by
    cases old <;> simp [result]
  have costIff : (∀ w, cost (carries w) ≤ n) ↔ 2 ≤ n := by
    refine ⟨fun h => h ⟨true,true⟩,fun h w => ?_⟩
    cases carries w
    · exact le_trans (by decide : 1 ≤ 2) h
    exact h
  have goals : remains carries (result old) see n f ↔ 2 ≤ n ∧ separatesPast see f := by
    simp only [remains,separatesPast,read,costIff]
  simp only [canChoose,canKeep,flow]
  exact ⟨stages.1.trans goals,stages.2.trans goals⟩

/-- All three delivery replies, even with the material, cannot
decide either of the two later questions for every route. -/
theorem insufficient (old : Bool) (n f : ℕ) :
    ¬canChoose d p q old n f (fun w (_ : Unit) => answers d p q w) := by
  intro h
  let u : Route := ⟨true,true⟩
  let v : Route := ⟨false,false⟩
  have same : answers d p q u = answers d p q v :=
    (outcome fr ne u).2.1.trans (outcome fr ne v).2.1.symm
  have needed := ((allRoutes fr ne _ _ _ _).1.mp h).2 u v rfl (by decide)
  simp [changed,same] at needed

def reports [DecidableEq I] (d : Two G) (p q : Past) (S : Finset I)
    (w : Route) (a : I) := if a ∈ S then some (input d p q w) else none

theorem copies [DecidableEq I] (S : Finset I) (w v : Route)
    (same : carries w = carries v) (diff : w.earlier ≠ v.earlier) :
    changed (reports d p q S w) (reports d p q S v) = S := by
  have e := mt (inputIff fr ne w v).mp (agreeSide w v same diff)
  ext a
  by_cases h : a ∈ S <;> simp [mem_changed,reports,h,e]

/-- S specifies who actually kept the input. The reader only
gets the remaining copies. No delivery orientation is supplied. -/
theorem inputSurvives [DecidableEq I] (S : Finset I) (old : Bool) (n f : ℕ) :
    (canChoose d p q old n f (reports d p q S) ↔ 2 ≤ n ∧ f < S.card) ∧
    (canKeep d p q old n f (reports d p q S) ↔ 2 ≤ n ∧ f < S.card) := by
  have eq : separatesPast (reports d p q S) f ↔ f < S.card := by
    constructor
    · intro h
      have diff : (⟨true,true⟩ : Route).earlier ≠ (⟨false,false⟩ : Route).earlier := by decide
      have ok := h ⟨true,true⟩ ⟨false,false⟩ rfl diff
      rwa [copies fr ne S ⟨true,true⟩ ⟨false,false⟩ rfl diff] at ok
    intro h w v same diff
    rw [copies fr ne S w v same diff]
    exact h
  rw [← eq]
  exact allRoutes fr ne old n f _

/-- The retained input alone does not identify the requested
stock. The contact with K does indispensable work. -/
theorem nameAlone (old : Bool) :
    ∃ w v, input d p q w = input d p q v ∧
      want d powers p q (result old w) ≠ want d powers p q (result old v) := by
  refine ⟨⟨true,true⟩,⟨false,true⟩,rfl,?_⟩
  apply (distinctResults fr (show p.val ≠ q.val from fun e => ne (Subtype.ext e))).ne
  cases old <;> decide

end
end InTime.Arrivals.Later
