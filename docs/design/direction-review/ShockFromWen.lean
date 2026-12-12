import WenBridges.ExactSummaryIffFibers
import SharedShock
import TwoSeeds

/-!
# What must a message say before we join?

TwoSeeds supplies the actual trajectory test. The new assumption is external:
one named support can go out, disabling all copies that depend on it.
A surviving copy suffices. We ask for coverage of every shock after adding an
arbitrary partner, not for identification of a population or a permanent warranty.
-/

namespace ShockFromWen

open Dao.Core.Observation
open WenBridges.ExactSummaryIffFibers (daoFromWen)

universe u v
variable {P : Type u} {Q : Type v}

/-- When extra losses delete separate copies, capped counts are necessary. -/
theorem countsIff (k : Nat) (say : SharedShock.Population → Q) :
    ExactSummary (fun z x => SharedShock.Guarantee k (SharedShock.join x z)) say ↔
    ∀ x y, say x = say y → SharedShock.q k x = SharedShock.q k y := by
  refine (daoFromWen _ _ _ _ say).trans ?_
  exact ⟨fun h x y eq => (SharedShock.contextIff k x y).mpr (h x y eq),
    fun h x y eq => (SharedShock.contextIff k x y).mp (h x y eq)⟩

abbrev Group (P : Type u) := List (Bool × P)
abbrev Event (P : Type u) := Bool × P

/-- An event specifies the common cut and the support that is down. Each copy
has its own line. A copy whose support is down cannot contribute. -/
def covers (x : Group P) (e : Event P) : Prop :=
  ∃ c ∈ x, TwoSeeds.persists c.1 e.1 ∧ c.2 ≠ e.2

-- Induct on the left list directly to keep the proof free of propext.
private theorem split {a : P} {xs ys : List P} (h : a ∈ xs ++ ys) :
    a ∈ xs ∨ a ∈ ys := by
  induction xs with
  | nil => exact Or.inr h
  | cons b bs ih =>
    cases h with
    | head => exact Or.inl (.head _)
    | tail _ h =>
      cases ih h with
      | inl l => exact Or.inl (.tail _ l)
      | inr r => exact Or.inr r

theorem combine (x y : Group P) (e : Event P) :
    covers (x ++ y) e ↔ covers x e ∨ covers y e := by
  constructor
  · rintro ⟨c, mem, h⟩
    cases split mem with
    | inl l => exact Or.inl ⟨c, l, h⟩
    | inr r => exact Or.inr ⟨c, r, h⟩
  · intro h
    cases h with
    | inl l =>
      obtain ⟨c, m, hc⟩ := l
      exact ⟨c, List.mem_append_left y m, hc⟩
    | inr r =>
      obtain ⟨c, m, hc⟩ := r
      exact ⟨c, List.mem_append_right x m, hc⟩

def safeAfter (extra x : Group P) := ∀ e, covers (x ++ extra) e

/-- The partner supplies the opposite type on two different supports, and
the requested type on the very support that would go out in event e. -/
def partner (a b : P) (e : Event P) : Group P :=
  [(e.1, e.2), (!e.1, a), (!e.1, b)]

private theorem misses (a b : P) (e : Event P) :
    ¬ covers (partner a b e) e := by
  rintro ⟨c, mem, alive, ok⟩
  have same := (TwoSeeds.survivesIff _ _).mp alive
  have ne : (!e.1) ≠ e.1 := by cases e.1 <;> exact nofun
  cases mem with
  | head => exact ok rfl
  | tail _ tail =>
    cases tail with
    | head => exact ne same
    | tail _ last =>
      cases last with
      | head => exact ne same
      | tail _ bad => cases bad

private theorem elsewhere [DecidableEq P] {a b : P} (diff : a ≠ b)
    (e d : Event P) (ne : d ≠ e) : covers (partner a b e) d := by
  by_cases eq : e.1 = d.1
  · exact ⟨(e.1,e.2), .head _, (TwoSeeds.survivesIff _ _).mpr eq,
      fun h => ne (Prod.ext eq.symm (Eq.symm h))⟩
  · have flip : (!e.1) = d.1 := by
      cases h : e.1 <;> cases k : d.1 <;> first | rfl | exact False.elim (eq (h.trans k.symm))
    have alive := (TwoSeeds.survivesIff _ _).mpr flip
    by_cases first : a = d.2
    · exact ⟨(!e.1,b), .tail _ (.tail _ (.head _)), alive,
        fun h => diff (first.trans (Eq.symm h))⟩
    · exact ⟨(!e.1,a), .tail _ (.head _), alive, first⟩

theorem testOne [DecidableEq P] {a b : P} (diff : a ≠ b)
    (x : Group P) (e : Event P) : safeAfter (partner a b e) x ↔ covers x e := by
  constructor
  · intro all
    exact ((combine _ _ _).mp (all e)).resolve_right (misses a b e)
  · intro h d
    apply (combine _ _ _).mpr
    by_cases same : d = e
    · cases same
      exact Or.inl h
    · exact Or.inr (elsewhere diff e d same)

/-- The act of joining with other groups forces the message to preserve
every single-event answer, even though the final question is only yes/no. -/
theorem messageIff [DecidableEq P] {a b : P} (diff : a ≠ b) (say : Group P → Q) :
    ExactSummary safeAfter say ↔
    ∀ x y, say x = say y → ∀ e, covers x e ↔ covers y e := by
  refine (daoFromWen _ _ _ safeAfter say).trans ?_
  constructor
  · intro h x y eq e
    exact (testOne diff x e).symm.trans ((h x y eq _).trans (testOne diff y e))
  · intro h x y eq z
    have same (d : Event P) : covers (x ++ z) d ↔ covers (y ++ z) d := by
      have xy := h x y eq d
      exact (combine x z d).trans ((or_congr xy Iff.rfl).trans (combine y z d).symm)
    exact ⟨fun hx d => (same d).mp (hx d), fun hy d => (same d).mpr (hy d)⟩

open Lean in
run_cmd do
  let env ← getEnv
  for n in [``countsIff, ``messageIff] do
    let deps := WenBridges.Guard.reach env n
    unless deps.contains ``WenCone.exact_summary_iff_fibers.DaoliKernelV2Export.exact_summary_iff_fibers do
      throwError "{n} does not reach the Wen export"
    if deps.contains ``Dao.Core.Observation.exactSummaryIffFibers then
      throwError "{n} uses the Dao proof instead"
  unless (WenBridges.Guard.reach env ``messageIff).contains ``TwoSeeds.survivesIff do
    throwError "messageIff lost its dependency on the local trajectories"

#print axioms countsIff
#print axioms combine
#print axioms testOne
#print axioms messageIff

end ShockFromWen
