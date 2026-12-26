import Dao.Alignment.Theory.Lineage

set_option genInjectivity false
set_option autoImplicit false

/-!
# Before the first shock, and between two shocks

**Main theorem.** `recoveryIff`: Under the isolating-shock hypothesis, persistence after preparation reduces to the stated reachability condition between shocks.

A local edge means the descendant is actually produced. A parent that can
stay present needs a self edge. All of a parent's edges are realized at
once, with no common capacity constraint. The shocks do not announce
themselves, and the same reproduction rule applies before and after them.

We count the descendants after preparation and after each recovery. An
empty intermediate generation cannot have any descendants. The first
result explains a backwards search without a horizon. The second gives
a two-shock test under an extra hypothesis on the possible losses.
-/

namespace Dao.Alignment.Lineage

open Dao.Core.Kernel.Unfolding

universe u v
variable {V : Type u} {H : Type v}

/-- Predecessors of a requirement on a descendant, using exactly n ticks.
This is inverse image along a relation, with an existential parent-to-child link. -/
def before (birth : V → V → Prop) : Nat → (V → Prop) → V → Prop
  | 0, K => K
  | n+1, K => fun x => ∃ y, birth x y ∧ before birth n K y

variable (birth : V → V → Prop)

/-- Forward spread from all founders in S. -/
def grow (n : Nat) (S : V → Prop) (y : V) : Prop :=
  ∃ x, S x ∧ before birth n (fun z => z = y) x

theorem beforeIff (n : Nat) (K : V → Prop) (x : V) :
    before birth n K x ↔ ∃ y, before birth n (fun z => z = y) x ∧ K y := by
  induction n generalizing x with
  | zero =>
    refine ⟨fun h => ⟨x, rfl, h⟩, ?_⟩
    rintro ⟨y, e, h⟩
    exact (show x = y from e).symm ▸ h
  | succ n ih =>
    constructor
    · rintro ⟨z, edge, reach⟩
      obtain ⟨y, path, ok⟩ := (ih z).mp reach
      exact ⟨y, ⟨z, edge, path⟩, ok⟩
    · rintro ⟨y, ⟨z, edge, path⟩, ok⟩
      exact ⟨z, edge, (ih z).mpr ⟨y, path, ok⟩⟩

/-- Only a surviving parent can contribute to the next generation. -/
def between (spared : H → V → Prop) (gap : H → Nat) : Process V H :=
  ⟨fun x h y => spared h x ∧ before birth (gap h) (fun z => z = y) x⟩

variable (spared : H → V → Prop) (gap : H → Nat)

/-- Start at the end of a word with all types. For each preceding shock
pull back along births and remove the parents killed by that shock. -/
def ancestors : List H → V → Prop
  | [] => fun _ => True
  | h :: hs => fun x => spared h x ∧ before birth (gap h) (ancestors hs) x

theorem ancestorsIff (hs : List H) (x : V) :
    ancestors birth spared gap hs x ↔ Feasible (between birth spared gap) x hs := by
  induction hs generalizing x with
  | nil => exact ⟨fun _ => ⟨x, .nil _⟩, fun _ => True.intro⟩
  | cons h hs ih =>
    constructor
    · rintro ⟨alive, path⟩
      obtain ⟨y, stem, viable⟩ := (beforeIff birth (gap h) _ x).mp path
      obtain ⟨z, tail⟩ := (ih y).mp viable
      exact ⟨z, .cons ⟨alive, stem⟩ tail⟩
    · rintro ⟨z, path⟩
      obtain ⟨y, ⟨alive, stem⟩, tail⟩ := traceConsIff.mp path
      exact ⟨alive, (beforeIff birth (gap h) _ x).mpr ⟨y, stem, (ih y).mpr ⟨z, tail⟩⟩⟩

/-- The existential founder may depend on the whole word. No founder
has to read that word. All of S are present from the start. -/
theorem foundersIff (prep : Nat) (S : V → Prop) :
    persists (between birth spared gap) (grow birth prep S) ↔
      ∀ hs, ∃ x, S x ∧ before birth prep (ancestors birth spared gap hs) x := by
  refine (persistsIff _ _).trans ?_
  constructor
  · intro ok hs
    obtain ⟨y, ⟨x, hx, stem⟩, tail⟩ := ok hs
    exact ⟨x, hx, (beforeIff birth prep _ x).mpr
      ⟨y, stem, (ancestorsIff birth spared gap hs y).mpr tail⟩⟩
  · intro ok hs
    obtain ⟨x, hx, live⟩ := ok hs
    obtain ⟨y, stem, tail⟩ := (beforeIff birth prep _ x).mp live
    exact ⟨y, ⟨x, hx, stem⟩, (ancestorsIff birth spared gap hs y).mp tail⟩

/-- With the ability to keep a copy, a deadline can be relaxed.
This is a property of the birth relation, not a property of time alone. -/
theorem moreTime (wait : ∀ x, birth x x) {n m : Nat} (le : n ≤ m)
    {K : V → Prop} {x : V} (h : before birth n K x) : before birth m K x := by
  induction le with
  | refl => exact h
  | step _ ih => exact ⟨x, wait x, ih⟩

/-- If every type might be the sole refuge, two successive shocks
test initial coverage and recovery of *every* type from the first hit.
Gaps may vary with the shock label, including two timings of the same loss. -/
theorem recoveryIff (inh : Nonempty V)
    (isolate : ∀ x, ∃ h, ∀ y, spared h y → y = x) (prep : Nat) (S : V → Prop) :
    persists (between birth spared gap) (grow birth prep S) ↔
      (∀ x, grow birth prep S x) ∧ (∀ h y, grow birth (gap h) (spared h) y) := by
  constructor
  · intro ok
    constructor
    · intro x
      obtain ⟨h, only⟩ := isolate x
      obtain ⟨a, ha, b, path⟩ := (persistsIff _ _).mp ok [h]
      exact only a (traceSingletonIff.mp path).1 ▸ ha
    · intro h y
      obtain ⟨k, only⟩ := isolate y
      obtain ⟨a, _, b, path⟩ := (persistsIff _ _).mp ok [h, k]
      obtain ⟨c, first, tail⟩ := traceConsIff.mp path
      have ec := only c (traceSingletonIff.mp tail).1
      subst c
      exact ⟨a, first⟩
  · rintro ⟨ready, restore⟩
    refine invariant _ (fun T => ∀ x, T x) ?_ ?_ ready
    · intro T full
      obtain ⟨v⟩ := inh
      exact ⟨v, full v⟩
    · intro T full h y
      obtain ⟨x, hx⟩ := restore h y
      exact ⟨x, full x, hx⟩

/-- For a common gap, even the most exposed survivor must regenerate
every type in the allotted time. A possible total loss is excluded here. -/
theorem fixedGapIff (ticks : Nat) (inh : Nonempty V)
    (some : ∀ h, ∃ x, spared h x) (isolate : ∀ x, ∃ h, ∀ y, spared h y → y = x)
    (prep : Nat) (S : V → Prop) :
    persists (between birth spared (fun _ => ticks)) (grow birth prep S) ↔
      (∀ x, grow birth prep S x) ∧
      (∀ x y, before birth ticks (fun z => z = y) x) := by
  refine (recoveryIff birth spared _ inh isolate prep S).trans ?_
  constructor
  · rintro ⟨ready, recover⟩
    refine ⟨ready, fun x y => ?_⟩
    obtain ⟨h, only⟩ := isolate x
    obtain ⟨a, live, path⟩ := recover h y
    exact only a live ▸ path
  · rintro ⟨ready, all⟩
    refine ⟨ready, fun h y => ?_⟩
    obtain ⟨x, hx⟩ := some h
    exact ⟨x, hx, all x y⟩

namespace SingleHit

/-- A structural lower bound for two different obligations. If the group
withstands losing the complement of K, but in a separate, quiet setting
any single type can recover a missing type, at least one *inside* K must
produce two distinct alternatives in the original graph. -/
theorem branchInside [DecidableEq V] (R : V → V → Prop) [∀ x y, Decidable (R x y)]
    (vs : List V) (cover : ∀ x, x ∈ vs) (S K : V → Prop) [∀ x, Decidable (K x)]
    (safe : withstands R S K) (lost : V) (missing : ¬ K lost)
    (returns : ∀ x, ∃ n, before (fun u v => u = v ∨ R u v) n (fun y => y = lost) x) :
    ∃ u v w, K u ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ R u v ∧ R u w := by
  obtain ⟨x, _, ⟨start, kx⟩, _, apart, ⟨D, post, dx⟩, _⟩ :=
    (withstandsIff R vs cover S K).mp safe
  clear start apart
  obtain ⟨n, path⟩ := returns x
  induction n generalizing x with
  | zero => exact (missing ((show x = lost from path) ▸ kx)).elim
  | succ n ih =>
    obtain ⟨y, edge, rest⟩ := path
    by_cases same : x = y
    · subst y
      exact ih x kx dx rest
    obtain ⟨z, other, ⟨child, kz⟩, dz⟩ := post x dx
    by_cases equal : y = z
    · subst y
      exact ih z kz dz rest
    exact ⟨x, y, z, kx, same, other, equal, edge.resolve_left same, child⟩

end SingleHit
end Dao.Alignment.Lineage
