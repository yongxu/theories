import GeneralInquiry
import Dao.Core.Composition
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Order.Preorder.Finite

/-!
What can a record still support after alternatives are withdrawn?
The chooser knows the permitted kinds and the reading of the hidden history.
The standard of comparison and the kind provided by each new realization
are explicit data. No right to decide, transmit or execute is inferred.
-/

namespace LaterChoice

def CanCarry {I M G R : Type} (read : I → M) (before : I → G → Prop)
    (kind : R → G) (after : I → R → Prop) : Prop :=
  ∀ permit : G → Prop,
    Dao.Core.Observation.Response.Shared
      (fun i => ∃ g, permit g ∧ before i g)
      read
      (fun i r => permit (kind r) ∧ after i r)

/-- Carrying opportunities across arbitrary withdrawals of kinds holds iff every
nonempty subfamily sharing a reading has a member whose formerly feasible kinds
are jointly deliverable across the subfamily, with one realization per kind.
The rule needs a default R on any reading with no remaining obligation. -/
theorem carryIff {I M G R : Type} (read : I → M) (before : I → G → Prop)
    (kind : R → G) (after : I → R → Prop) [Nonempty R] :
    CanCarry read before kind after ↔
      ∀ m (U : I → Prop),
        (∃ i, U i) →
        (∀ i, U i → read i = m) →
        ∃ i, U i ∧ ∀ g, before i g → ∃ r, kind r = g ∧ ∀ j, U j → after j r := by
  constructor
  · intro h m U ⟨i₀, hi₀⟩ hSame
    refine Classical.byContradiction fun hNo => ?_
    -- Permit exactly the kinds not jointly deliverable across `U`.
    let permit : G → Prop := fun g => ¬∃ r, kind r = g ∧ ∀ j, U j → after j r
    have hLive : ∀ i, U i → ∃ g, permit g ∧ before i g := fun i hi =>
      Classical.byContradiction fun hDead =>
        hNo ⟨i, hi, fun g hbg =>
          Classical.byContradiction fun hNotDeliv => hDead ⟨g, hNotDeliv, hbg⟩⟩
    obtain ⟨f, hf⟩ := h permit
    have hAll : ∀ j, U j → permit (kind (f m)) ∧ after j (f m) := by
      intro j hj
      have hfj := hf j (hLive j hj)
      rw [hSame j hj] at hfj
      exact hfj
    exact (hAll i₀ hi₀).1 ⟨f m, rfl, fun j hj => (hAll j hj).2⟩
  · intro hCarry permit
    refine (GeneralInquiry.sharedIff _ read _).mpr fun m => ?_
    let U : I → Prop := fun i => read i = m ∧ ∃ g, permit g ∧ before i g
    by_cases hNe : ∃ i, U i
    · obtain ⟨i, ⟨_, g, hpg, hbig⟩, hiCarry⟩ := hCarry m U hNe (fun _ hi => hi.1)
      obtain ⟨r, hkr, hAll⟩ := hiCarry g hbig
      exact ⟨r, fun j hjb hjm => ⟨hkr.symm ▸ hpg, hAll j ⟨hjm, hjb⟩⟩⟩
    · obtain ⟨r⟩ := ‹Nonempty R›
      exact ⟨r, fun j hjb hjm => False.elim (hNe ⟨j, hjm, hjb⟩)⟩

/-- Fix the possibilities at their later values. Impossible histories place
no demand on the rule, even if they used to have a way forward. -/
def CanAdapt {I M A : Type} (read : I → M) (ok : I → A → Prop) : Prop :=
  CanCarry read ok id ok

/-- Adapting to arbitrary action withdrawals holds iff every nonempty subfamily
sharing a reading has a member whose feasible set is contained in all others'.
A default A covers readings with no permitted feasible action. -/
theorem adaptIffLeast {I M A : Type} (read : I → M) (ok : I → A → Prop) [Nonempty A] :
    CanAdapt read ok ↔
      ∀ m (U : I → Prop),
        (∃ i, U i) →
        (∀ i, U i → read i = m) →
        ∃ i, U i ∧ ∀ j, U j → ∀ a, ok i a → ok j a := by
  refine (carryIff read ok id ok).trans ⟨?_, ?_⟩
  · intro h m U hNe hSame
    obtain ⟨i, hi, hCarry⟩ := h m U hNe hSame
    refine ⟨i, hi, fun j hj a hia => ?_⟩
    obtain ⟨r, rfl, hAll⟩ := hCarry a hia
    exact hAll j hj
  · intro h m U hNe hSame
    obtain ⟨i, hi, hiMin⟩ := h m U hNe hSame
    exact ⟨i, hi, fun a hia => ⟨a, rfl, fun j hj => hiMin j hj a hia⟩⟩

/-- Singleton loss: even one formerly feasible kind lost at `i` blocks
`CanCarry`, no matter how fine the observation `read` is, without `[Nonempty R]`. -/
theorem singletonLoss {I M G R : Type} {read : I → M} {before : I → G → Prop}
    {kind : R → G} {after : I → R → Prop}
    (h : CanCarry read before kind after) {i : I} {g : G} (hbg : before i g) :
    ∃ r, kind r = g ∧ after i r := by
  obtain ⟨f, hf⟩ := h (· = g)
  exact ⟨f (read i), hf i ⟨g, rfl, hbg⟩⟩

variable {I M A : Type} (read : I → M) (ok : I → A → Prop)

/-- When each fibre of `read` realizes only finitely many distinct feasible sets
(allowing `I` to be infinite), adapting to arbitrary action withdrawals holds iff
feasible sets are pairwise nested on every fibre. -/
theorem adaptIffFiniteProfiles [Nonempty A]
    (hFin : ∀ m, Set.Finite {p : A → Prop | ∃ i, read i = m ∧ ok i = p}) :
    CanAdapt read ok ↔
      ∀ i j, read i = read j → (∀ a, ok i a → ok j a) ∨ (∀ a, ok j a → ok i a) := by
  refine (adaptIffLeast read ok).trans ⟨?_, ?_⟩
  · intro hMin i j hij
    obtain ⟨k, rfl | rfl, hkMin⟩ := hMin (read i) (fun k => k = i ∨ k = j) ⟨i, Or.inl rfl⟩
      (by rintro k (rfl | rfl); exacts [rfl, hij.symm])
    · exact Or.inl (hkMin j (Or.inr rfl))
    · exact Or.inr (hkMin i (Or.inl rfl))
  · intro hNest m U hNe hSame
    have hImg : (ok '' {i | U i}).Finite :=
      (hFin m).subset fun _ ⟨i, hi, hp⟩ => ⟨i, hSame i hi, hp⟩
    obtain ⟨i, hi, hMin⟩ := Set.Finite.exists_minimalFor' ok {i | U i} hImg hNe
    refine ⟨i, hi, fun j hj => ?_⟩
    exact (hNest i j ((hSame i hi).trans (hSame j hj).symm)).elim id (hMin hj)

/-- Finite histories suffice, regardless of the size of the action space. -/
theorem adaptIffNested [Finite I] [Nonempty A] :
    CanAdapt read ok ↔
      ∀ i j, read i = read j → (∀ a, ok i a → ok j a) ∨ (∀ a, ok j a → ok i a) :=
  adaptIffFiniteProfiles read ok fun m => (Set.toFinite {i | read i = m}).image ok

/-- Corollary for a finite action type `A`, allowing the index type `I` to be infinite. -/
theorem adaptIffFiniteActions [Finite A] [Nonempty A] :
    CanAdapt read ok ↔
      ∀ i j, read i = read j → (∀ a, ok i a → ok j a) ∨ (∀ a, ok j a → ok i a) :=
  adaptIffFiniteProfiles read ok fun _ =>
    Set.finite_univ.finite_subsets.subset fun _ _ _ _ => trivial

/-- A stronger demand. The rule also has to distinguish impossibility. -/
def CanReport (read : I → M) (ok : I → A → Prop) : Prop :=
  ∀ permit : A → Prop,
    Dao.Core.Observation.Response.Shared
      (fun _ => True)
      read
      (fun i (a : Option A) =>
        (a = none ∧ ¬∃ b, permit b ∧ ok i b) ∨
        ∃ b, a = some b ∧ permit b ∧ ok i b)

/-- Also reporting when no permitted feasible action remains requires exact agreement
of feasible sets on every fibre of `read`, without finiteness or nonemptiness of `A`.
`none` serves whenever no history with this reading can still act. -/
theorem reportIffEqual :
    CanReport read ok ↔ ∀ i j, read i = read j → ∀ a, ok i a ↔ ok j a := by
  constructor
  · intro h
    have imp : ∀ i j, read i = read j → ∀ a, ok i a → ok j a := by
      intro i j hij a hia
      obtain ⟨f, hf⟩ := h (· = a)
      have hfi : f (read i) = some a := by
        rcases hf i trivial with ⟨_, hno⟩ | ⟨b, hfb, rfl, _⟩
        · exact False.elim (hno ⟨a, rfl, hia⟩)
        · exact hfb
      rcases hf j trivial with ⟨hnone, _⟩ | ⟨b, _, rfl, hjb⟩
      · rw [← hij, hfi] at hnone
        cases hnone
      · exact hjb
    exact fun i j hij a => ⟨imp i j hij a, imp j i hij.symm a⟩
  · intro hEq permit
    refine (GeneralInquiry.sharedIff _ read _).mpr fun m => ?_
    by_cases hFound : ∃ i, read i = m ∧ ∃ b, permit b ∧ ok i b
    · obtain ⟨i₀, hi₀, b, hpb, hok⟩ := hFound
      refine ⟨some b, fun i _ him => Or.inr ⟨b, rfl, hpb, ?_⟩⟩
      exact (hEq i₀ i (hi₀.trans him.symm) b).mp hok
    · refine ⟨none, fun i _ him => Or.inl ⟨rfl, ?_⟩⟩
      rintro ⟨b, hpb, hok⟩
      exact hFound ⟨i, him, b, hpb, hok⟩

open Dao.Core.Composition Dao.Core.Observation

/-- Given finitely many feasible sets per reading and nonempty actions, adapting to arbitrary action
withdrawals is equivalent to each reading fibre admitting some safe total
preorder for `fun a i => ok i.val a` (which may depend on the reading `z`). -/
theorem adaptIffFibrePreorder [Nonempty A]
    (hFin : ∀ m, Set.Finite {p : A → Prop | ∃ i, read i = m ∧ ok i = p}) :
    CanAdapt read ok ↔
      ∀ z : M, ∃ P : TotalPreorder {i : I // read i = z},
        SafeOrder (fun a (i : {i : I // read i = z}) => ok i.val a) P.le := by
  refine (adaptIffFiniteProfiles read ok hFin).trans ?_
  constructor
  · intro hNest z
    refine (Dao.Core.Composition.totalSafeIffNested
      (fun a (i : {i : I // read i = z}) => ok i.val a)).mpr ?_
    intro s t
    exact hNest s.val t.val (s.property.trans t.property.symm)
  · intro hFib i j hij
    have hNest :=
      (Dao.Core.Composition.totalSafeIffNested
        (fun a (k : {k : I // read k = read j}) => ok k.val a)).mp (hFib (read j))
    exact hNest ⟨i, hij⟩ ⟨j, rfl⟩

/-- Reporting either a permitted feasible action or the absence of one holds iff
`read` is an exact summary of `fun a i => ok i a`. Neither finiteness nor
nonemptiness is needed. -/
theorem reportIffExactSummary :
    CanReport read ok ↔ ExactSummary (fun a i => ok i a) read :=
  (reportIffEqual read ok).trans
    (Dao.Core.Observation.exactSummaryIffFibers (fun a i => ok i a) read).symm

/-- Every finite sample works for every withdrawal. Across all histories
together, even permitting every action fails. -/
theorem finiteSamplesMiss :
    (∀ (J : Type) [Finite J] (need : J → Nat),
      CanAdapt (fun _ : J => ()) (fun j a => need j ≤ a)) ∧
    ¬ CanAdapt (fun _ : Nat => ()) (· ≤ ·) := by
  constructor
  · intro J _ need
    rw [adaptIffNested]
    intro i j _
    exact (Nat.le_total (need j) (need i)).imp (fun h _ => h.trans) (fun h _ => h.trans)
  · intro h
    obtain ⟨f, hf⟩ := h (fun _ => True)
    exact Nat.not_succ_le_self (f ()) (hf (f () + 1) ⟨f () + 1, trivial, Nat.le_refl _⟩).2

#print axioms carryIff
#print axioms adaptIffLeast
#print axioms singletonLoss
#print axioms adaptIffFiniteProfiles
#print axioms adaptIffNested
#print axioms adaptIffFiniteActions
#print axioms reportIffEqual
#print axioms adaptIffFibrePreorder
#print axioms reportIffExactSummary
#print axioms finiteSamplesMiss

end LaterChoice
