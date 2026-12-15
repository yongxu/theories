import Redirection

/-!
# RepairPaths: Multi-Repair Recovery Paths Without a Pre-Designated Remedy

Removes the assumption of a single pre-designated repair event `r` and any pre-installed correct
gate. Under mutually exclusive commitments `act`, once a commitment `d` has already occurred at a
reachable `(x, v)` under live fixed-menu `Serves` for `aftercare`, every active non-optional
`pulse` step must belong to the `repair` class (which may contain many events), and no further
`act` commitment can occur along the path:
- `repairs H repair` restricts `H` to transitions whose event satisfies `repair`.
- `Reopened H repair k x` states that `k` is neither seen nor available at `x`, yet some finite
  `repairs`-path from `x` reaches a state where `k` is seen or available.
- `repairs_reach` and `repairs_new` show that `repairs`-paths stay inside `D` and only add events
  in `repair`.
- `Serves.to_access` extracts from live service an existing finite `pulse`-path (and hence a
  `repairs`-path) from `(x, v)` to a reachable `(z.1, z.2)` satisfying `access H k z.1 d` whenever
  `d` remains non-`good` along all `repairs`-reachable states from `x`.
- `Serves.reopening` concludes `Reopened H repair k x` when `access H k x d` is initially shut.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt

open Intrinsic.System

universe u

variable {S E M V : Type u} {D : System S} {H : Presentation D E} {B : Type}
  {menu : B → E → Prop} {route : E → Option M} {step : M → V → V} {init : V} {pick : V → B}
  {act repair : E → Prop} {good : S → E → Prop} {d k r : E} {x y : S} {v : V}

/-- Subsystem of `H` allowing only transitions whose event belongs to `repair`. -/
abbrev repairs (H : Presentation D E) (repair : E → Prop) : System S :=
  gated H (fun _ e => repair e)

/-- Downstream event `k` is closed at `x` (neither seen nor available), yet some finite
`repairs`-path from `x` reaches a state where `k` is seen or available. -/
def Reopened (H : Presentation D E) (repair : E → Prop) (k : E) (x : S) : Prop :=
  ¬(H.seen x k ∨ Available H k x) ∧
    ∃ y, (repairs H repair).Reach x y ∧ (H.seen y k ∨ Available H k y)

/-- Every `repairs`-path is a valid path in the underlying system `D`. -/
theorem repairs_reach (path : (repairs H repair).Reach x y) : D.Reach x y := by
  induction path with
  | refl => exact Reach.refl x
  | tail _ hstep ih =>
    rcases hstep with ⟨_, hadd, _⟩
    exact Reach.tail ih hadd.1

/-- Any event seen at the end of a `repairs`-path was either already seen at the start or
belongs to `repair`. -/
theorem repairs_new (path : (repairs H repair).Reach x y) {p : E} (hy : H.seen y p) :
    H.seen x p ∨ repair p := by
  revert hy
  induction path with
  | refl =>
    intro hx
    exact Or.inl hx
  | tail _ hstep ih =>
    intro hv
    rcases hstep with ⟨_, hadd, hrep⟩
    rcases (hadd.seen p).mp hv with hprev | rfl
    · exact ih hprev
    · exact Or.inr hrep

/-- Along any `pulse`-path from a reachable `(x, v)` where an exclusive `act` event `d` has
already occurred, every active step must be a `repair` event and the joint state stays `Running`. -/
private theorem pulse_repairs
    (ex : Exclusive H act) (reach : Running H menu route step init pick x v)
    (hd : act d) (past : H.seen x d) {z : S × V}
    (path : (pulse H (aftercare H act repair good (access H k)) (fixedMenus menu)
      route step init pick).Reach (x, v) z) :
    (repairs H repair).Reach x z.1 ∧ Running H menu route step init pick z.1 z.2 := by
  induction path with
  | refl =>
    exact ⟨Reach.refl x, reach⟩
  | tail _ hstep ih =>
    rcases hstep with ⟨e, hadd, hsup, hno, hburst⟩
    have hor : act e ∨ repair e := Classical.byContradiction hno
    have hseen : H.seen _ d := (H.reach_iff x _).mp (repairs_reach ih.1) d past
    have hrep : repair e := hor.elim
      (fun he => False.elim (Offer.empty ex ⟨he, _, hadd⟩ d hseen hd))
      id
    exact ⟨Reach.tail ih.1 ⟨e, hadd, hrep⟩,
      Burst.reach hburst (Reach.tail ih.2 (Or.inl ⟨e, hadd, hsup, rfl⟩))⟩

/-- From a reachable `(x, v)` where an exclusive `act` event `d` is already seen and remains
non-`good` across all `repairs`-reachable states from `x`, live fixed-menu `Serves` for
`aftercare` guarantees the existence of a finite `pulse`-path (and `repairs`-path) to a
reachable state `z` satisfying `access H k z.1 d`. -/
theorem Serves.to_access
    (ok : Serves H (aftercare H act repair good (access H k)) (fixedMenus menu) route step init pick)
    (ex : Exclusive H act) (reach : Running H menu route step init pick x v)
    (hd : act d) (past : H.seen x d)
    (wrong : ∀ y, (repairs H repair).Reach x y → ¬good y d) :
    ∃ z, (pulse H (aftercare H act repair good (access H k)) (fixedMenus menu)
      route step init pick).Reach (x, v) z ∧
      (repairs H repair).Reach x z.1 ∧ Running H menu route step init pick z.1 z.2 ∧ access H k z.1 d := by
  rcases (ok.progress (x, v) reach).reaches with ⟨z, hdone, hpath⟩
  rcases pulse_repairs ex reach hd past hpath with ⟨hrep, hrun⟩
  have hset : Settled H act good (access H k) z.1 :=
    Classical.byContradiction fun hns => hdone (Or.inr hns)
  have hzd : H.seen z.1 d := (H.reach_iff x z.1).mp (repairs_reach hrep) d past
  exact ⟨z, hpath, hrep, hrun, (hset d hd hzd).resolve_left (wrong z.1 hrep)⟩

/-- Under the hypotheses of `Serves.to_access`, if `access H k x d` is initially shut at `x`,
then `Reopened H repair k x` holds. -/
theorem Serves.reopening
    (ok : Serves H (aftercare H act repair good (access H k)) (fixedMenus menu) route step init pick)
    (ex : Exclusive H act) (reach : Running H menu route step init pick x v)
    (hd : act d) (past : H.seen x d)
    (wrong : ∀ y, (repairs H repair).Reach x y → ¬good y d)
    (shut : ¬access H k x d) : Reopened H repair k x := by
  rcases ok.to_access ex reach hd past wrong with ⟨z, _, hrep, _, hacc⟩
  exact ⟨shut, z.1, hrep, hacc⟩

end Intrinsic.Repair.Receipt
