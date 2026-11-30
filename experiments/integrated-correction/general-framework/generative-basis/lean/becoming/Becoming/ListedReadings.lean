import Becoming.Identification
import Becoming.InternalModel

/-!
# A finite record fixes the readings of a held regulator with listed parts

`Identification.bounded_agree` fixes two reading sequences with at most `N` and `N'` states by
their agreement before `N + N' - 1`. Given two distinct reading values, the bound is attained
(`Identification.bounded_agree_exact`) and no record length serves every bound
(`Identification.prefix_short`). This module joins that law to listed orbits and to the
regulators of `Becoming.InternalModel`. Two orbits that lie in lists of lengths `m` and `n`,
read through any readings, agree at every step once they agree before `m + n - 1`
(`agree_of_listed`). For a regulator that holds its sensed value, with its internal and active
parts listed on the window of `listed_orbit_returns`, every iterate of its frozen map from the
pair at step one lies among the listed pairs (`frozen_orbit_listed`). For two such regulators
with pair-list lengths `p` and `q`, chosen readings of their internal and active parts that
agree at steps `1` through `p + q - 1` agree at every step from one (`held_readings_agree`).

These are autonomous statements: along a held course, from step one, the internal and active
parts follow a map with no external argument. The list sizes and holding are supplied.
Robustness over a family of entries and dynamics driven by inputs are not treated.
-/

namespace Becoming
namespace ListedReadings

universe u v w

/-- For orbits listed in lengths m and n, agreement on the first m + n - 1 readings gives
agreement at every time. Duplicates in either list are allowed. -/
theorem agree_of_listed {A : Type u} {B : Type v} {O : Type w}
    {f : A → A} {g : B → B} {a : A} {b : B} (r : A → O) (s : B → O)
    {la : List A} {lb : List B}
    (ha : ∀ t, Law.orbit f a t ∈ la) (hb : ∀ t, Law.orbit g b t ∈ lb)
    (agree : ∀ t, t + 1 < la.length + lb.length → r (Law.orbit f a t) = s (Law.orbit g b t)) :
    ∀ t, r (Law.orbit f a t) = s (Law.orbit g b t) :=
  have addOne : ∀ m t : Nat, t < m - 1 → t + 1 < m
    | 0, t, h => False.elim (Nat.not_lt_zero t h)
    | m + 1, _, h => Nat.succ_lt_succ (show _ < m from h)
  Identification.bounded_agree
    (Identification.statesBelow_iff_lasso.mpr (Learning.lasso_of_held ha r))
    (Identification.statesBelow_iff_lasso.mpr (Learning.lasso_of_held hb s))
    (fun t early => agree t (addOne _ t early))

open Generative Blanket BlanketCouplings RequisiteVariety InternalModel

/-- Listing a held regulator's parts at course steps one through one plus the product bound
lists every iterate of its frozen map, from the pair at step one, among the same pairs. -/
theorem frozen_orbit_listed {I S A E : Type} (b : Blanketed I S A E)
    {o : S} {x : Parts I S A E} (held : HeldAt b o x) (is : List I) (as : List A)
    (listed : ∀ k, k ≤ is.length * as.length →
      (b.course x (1 + k)).internal ∈ is ∧ (b.course x (1 + k)).active ∈ as) :
    ∀ t, Law.orbit (frozen b o) (agentParts (b.course x 1)) t ∈ pairsOf is as := by
  obtain ⟨i, k, pos, bound, back⟩ := listed_orbit_returns b held is as listed
  intro t
  obtain ⟨j, early, same⟩ := orbit_below pos back t t (Nat.le_refl t)
  obtain ⟨hi, ha⟩ := listed j (Nat.le_trans (Nat.le_of_lt early) bound)
  rw [← same, ← held_runs_frozen b held j]
  exact mem_pairsOf hi ha

/-- Two held regulators' part readings agree from step one if they agree there for the sum
of the two product bounds minus one samples. Each component listing covers its own window. -/
theorem held_readings_agree {I S A E J T B F : Type} {O : Type w}
    (b : Blanketed I S A E) (c : Blanketed J T B F)
    {o : S} {v : T} {x : Parts I S A E} {y : Parts J T B F}
    (hx : HeldAt b o x) (hy : HeldAt c v y)
    (is : List I) (as : List A) (js : List J) (bs : List B)
    (lx : ∀ k, k ≤ is.length * as.length →
      (b.course x (1 + k)).internal ∈ is ∧ (b.course x (1 + k)).active ∈ as)
    (ly : ∀ k, k ≤ js.length * bs.length →
      (c.course y (1 + k)).internal ∈ js ∧ (c.course y (1 + k)).active ∈ bs)
    (r : I × A → O) (s : J × B → O)
    (agree : ∀ k, k + 1 < is.length * as.length + js.length * bs.length →
      r (agentParts (b.course x (1 + k))) = s (agentParts (c.course y (1 + k)))) :
    ∀ k, r (agentParts (b.course x (1 + k))) = s (agentParts (c.course y (1 + k))) := by
  have sizeX := (length_pairsOf as is).trans (Nat.mul_comm _ _)
  have sizeY := (length_pairsOf bs js).trans (Nat.mul_comm _ _)
  intro k
  rw [held_runs_frozen b hx, held_runs_frozen c hy]
  apply agree_of_listed r s (frozen_orbit_listed b hx is as lx) (frozen_orbit_listed c hy js bs ly)
  intro j early
  rw [sizeX, sizeY] at early
  rw [← held_runs_frozen b hx, ← held_runs_frozen c hy]
  exact agree j early

end ListedReadings
end Becoming
