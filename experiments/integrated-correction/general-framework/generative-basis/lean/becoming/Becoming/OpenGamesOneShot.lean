import Becoming.OpenGames
import Becoming.EndogenousOrder
import Becoming.Equilibria

/-!
# The stock's one-shot equilibrium is two decisions wired in parallel

Two decisions from finite nonempty menus `a₁ :: as₁` and `a₂ :: as₂`, played at once and closed by
the payoffs `r₁`, `r₂` of both moves (`OpenGames.oneShot`, `OpenGames.oneShotClose`), are at
equilibrium exactly where their moves are a two-chooser pure Nash equilibrium,
`EndogenousOrder.PureNash`, on any two Boolean menus admitting exactly the moves of those lists
(`par_decisions_equil_iff_pureNash`). So the stock's `PureNash` on finitely listed menus, and with
symmetric payoffs and one menu `Weighting.MutualBest` (`EndogenousOrder.sym_pureNash_iff_mutualBest`),
is the case of parallel wiring of decisions. `PureNash` on a menu admitting infinitely many moves,
such as all of `Nat`, is not covered. Two cases follow by proof term:

* the prisoner's dilemma witness of `Weighting.Restraint`: on the wide menu, the only equilibrium of
  the composite is that both take (`par_restraint_iff`, through `Weighting.Restraint.wide_best_iff`);
* matching pennies has no pure Nash equilibrium on the full Boolean menu (`pennies_no_pureNash`).
  It is the case of the second conjunct of `Equilibria.MatchingPennies.no_equilibrium` (through that
  module's improvement-path equilibrium), carried point by point along `pennies_utility_fst` and
  `pennies_utility_snd`: on `Bool`, the components of `OpenGames.Pennies.utility` are `matcher` and
  `mismatcher`. It also reads off the parallel composite with no equilibrium (`Pennies.par_none`).
  No earlier statement that a pure equilibrium can fail to exist was found in the stock's statements
  (a shape search for negated existence of `PureNash`, `MutualBest` or `Perfect`); the stock's
  `EndogenousOrder.course_menu_widening_nash_obstruction` is a shift to a unique equilibrium on a
  widened menu, not a failure.

On menus listed by finite nonempty lists and for moves on them, the equilibria of two decisions at
once are exactly the equilibria of `Equilibria`'s pair game of the two menus under the two payoffs
(`par_decisions_equil_iff_equilibrium`): `par_decisions_equil_iff_pureNash` followed by
`Equilibria.two_equilibrium_iff_pureNash`.

The Mathlib side's static pure Nash equilibrium of a public game is
`ConstructiveSynthesis.APS.static_nash_in_selfGenSet` (`ConstructiveSynthesis.APSSelfGeneration`).
-/

namespace Becoming.OpenGames

/-- **Two decisions at once are at equilibrium exactly at a pure Nash equilibrium.** Where the Boolean
menus `menu₁`, `menu₂` admit exactly the moves of the lists `a₁ :: as₁`, `a₂ :: as₂`, a profile of
the parallel composite of the two decisions, closed by the payoffs `r₁`, `r₂`, is at equilibrium iff
its two moves are an `EndogenousOrder.PureNash` on those menus. -/
theorem par_decisions_equil_iff_pureNash {A : Type} {a₁ a₂ : A} {as₁ as₂ : List A} {r₁ r₂ : A → A → Nat}
    (menu₁ menu₂ : A → Bool) (lists₁ : ∀ z, menu₁ z = true ↔ z ∈ a₁ :: as₁)
    (lists₂ : ∀ z, menu₂ z = true ↔ z ∈ a₂ :: as₂) (p : (oneShot a₁ as₁ a₂ as₂).Strat) :
    (oneShot a₁ as₁ a₂ as₂).Equil ((), ()) (oneShotClose r₁ r₂) p ↔
      EndogenousOrder.PureNash r₁ r₂ menu₁ menu₂ (p.1 ()) (p.2 ()) :=
  ⟨fun h => ⟨(lists₁ _).mpr h.1.1, (lists₂ _).mpr h.2.1,
      fun x' hx => h.1.2 x' ((lists₁ x').mp hx), fun y' hy => h.2.2 y' ((lists₂ y').mp hy)⟩,
   fun h => ⟨⟨(lists₁ _).mp h.1, fun x' hx => h.2.2.1 x' ((lists₁ x').mpr hx)⟩,
      ⟨(lists₂ _).mp h.2.1, fun y' hy => h.2.2.2 y' ((lists₂ y').mpr hy)⟩⟩⟩

/-- The full Boolean menu admits exactly `false` and `true`; `Weighting.Restraint.wide` is this menu. -/
theorem full_menu_lists (z : Bool) : (fun _ => true : Bool → Bool) z = true ↔ z ∈ [false, true] :=
  ⟨fun _ => match z with
    | false => List.Mem.head _
    | true => List.Mem.tail _ (List.Mem.head _), fun _ => rfl⟩

/-- **The prisoner's dilemma as two decisions at once**: with `Weighting.Restraint.ownScore`, the only
equilibrium of the parallel composite is that both take. -/
theorem par_restraint_iff (p : (oneShot false [true] false [true]).Strat) :
    (oneShot false [true] false [true]).Equil ((), ())
        (oneShotClose Weighting.Restraint.ownScore (fun x y => Weighting.Restraint.ownScore y x)) p ↔
      p.1 () = true ∧ p.2 () = true :=
  (par_decisions_equil_iff_pureNash (r₁ := Weighting.Restraint.ownScore)
      (r₂ := fun x y => Weighting.Restraint.ownScore y x) Weighting.Restraint.wide Weighting.Restraint.wide
      full_menu_lists full_menu_lists p).trans
    ((EndogenousOrder.sym_pureNash_iff_mutualBest Weighting.Restraint.ownScore Weighting.Restraint.wide
        (p.1 ()) (p.2 ())).trans
      (Weighting.Restraint.wide_best_iff (p.1 ()) (p.2 ())))

/-- **Two decisions at once are at equilibrium exactly at an equilibrium of the pair game.** Where the
Boolean menus `menu₁`, `menu₂` admit exactly the moves of the lists `a₁ :: as₁`, `a₂ :: as₂`, and the
profile's two moves are on those menus, the profile is at equilibrium in the parallel composite closed
by `r₁`, `r₂` iff its moves are an `Equilibria.Equilibrium` of the pair game
`Equilibria.twoDev menu₁ menu₂` under `Equilibria.byUtility (Equilibria.twoUtility r₁ r₂)`:
`par_decisions_equil_iff_pureNash` followed by `Equilibria.two_equilibrium_iff_pureNash`. -/
theorem par_decisions_equil_iff_equilibrium {A : Type} {a₁ a₂ : A} {as₁ as₂ : List A}
    {r₁ r₂ : A → A → Nat} (menu₁ menu₂ : A → Bool) (lists₁ : ∀ z, menu₁ z = true ↔ z ∈ a₁ :: as₁)
    (lists₂ : ∀ z, menu₂ z = true ↔ z ∈ a₂ :: as₂) (p : (oneShot a₁ as₁ a₂ as₂).Strat)
    (h₁ : menu₁ (p.1 ()) = true) (h₂ : menu₂ (p.2 ()) = true) :
    (oneShot a₁ as₁ a₂ as₂).Equil ((), ()) (oneShotClose r₁ r₂) p ↔
      Equilibria.Equilibrium (Equilibria.twoDev menu₁ menu₂)
        (Equilibria.byUtility (Equilibria.twoUtility r₁ r₂)) (p.1 (), p.2 ()) :=
  (par_decisions_equil_iff_pureNash (r₁ := r₁) (r₂ := r₂) menu₁ menu₂ lists₁ lists₂ p).trans
    (Equilibria.two_equilibrium_iff_pureNash (rank₁ := r₁) (rank₂ := r₂) h₁ h₂).symm

/-- On `Bool`, the first component of `Pennies.utility` is `Equilibria.MatchingPennies.matcher`. -/
theorem pennies_utility_fst (a b : Bool) : (Pennies.utility a b).1 = Equilibria.MatchingPennies.matcher a b := by
  cases a <;> cases b <;> rfl

/-- On `Bool`, the second component of `Pennies.utility` is `Equilibria.MatchingPennies.mismatcher`. -/
theorem pennies_utility_snd (a b : Bool) :
    (Pennies.utility a b).2 = Equilibria.MatchingPennies.mismatcher a b := by
  cases a <;> cases b <;> rfl

/-- **Matching pennies has no pure Nash equilibrium** on the full Boolean menu. The case of the second
conjunct of `Equilibria.MatchingPennies.no_equilibrium`: each inequality of a supposed `PureNash` is
carried, one point at a time, along `pennies_utility_fst` and `pennies_utility_snd` (no function
extensionality is used). The same fact also reads off the parallel composite with no equilibrium,
`Pennies.par_none`, through `par_decisions_equil_iff_pureNash` at `full_menu_lists`. -/
theorem pennies_no_pureNash : ¬ ∃ x y, EndogenousOrder.PureNash (fun a b => (Pennies.utility a b).1)
    (fun a b => (Pennies.utility a b).2) (fun _ => true) (fun _ => true) x y :=
  fun ⟨x, y, h⟩ => Equilibria.MatchingPennies.no_equilibrium.2 x y
    ⟨h.1, h.2.1,
     fun x' m => Nat.le_trans (Nat.le_of_eq (pennies_utility_fst x' y).symm)
       (Nat.le_trans (h.2.2.1 x' m) (Nat.le_of_eq (pennies_utility_fst x y))),
     fun y' m => Nat.le_trans (Nat.le_of_eq (pennies_utility_snd x y').symm)
       (Nat.le_trans (h.2.2.2 y' m) (Nat.le_of_eq (pennies_utility_snd x y)))⟩

end Becoming.OpenGames
