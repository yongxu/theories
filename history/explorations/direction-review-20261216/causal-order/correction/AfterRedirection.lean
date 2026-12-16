import Redirection

/-!
# AfterRedirection: Reachability and Persistent Consequences Across All Physical Futures

Without assuming `readyR`, `readyK`, always-effective remedies, or unique `good` solutions (no
`aftercare_forced`), this module establishes physical-future reachability and persistent
post-repair obligations under live fixed-menu service (`Serves`):
- `Serves.follow_through`: once a committed `act` event `d` and the sole repair event `r` have both
  occurred at a `Running` cut `j`, every physical future `t` reachable via `D.Reach j t` remains
  `Running`-reachable and satisfies `good t d ∨ fixed t d` (allowing multiple `good` solutions).
- `Redirection.persists`: along every physical future `t` of the repaired cut `j` in a
  `Redirection` witness, live `Running` reachability persists, `b` and `s` remain seen, `a` remains
  permanently absent, and either `k` has already occurred or `k` immediately `Passes` at `t` across
  every reachable memory.
- `Redirection.terminal`: at any physically terminal future `t` of `j`, `k` must already have
  occurred.

Scope note: `Redirection.persists` guarantees that `k` stays either already seen or immediately
passable at every physical future of `j`, and `Redirection.terminal` forces `H.seen t k` at
terminal cuts; it does not rule out indefinite postponement of `k`, pure replay bursts without
physical progress, or unbounded concurrent non-`k` activity.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt

open Intrinsic.System

universe u

variable {S E M V : Type u} {D : System S} {H : Presentation D E} {B : Type}
  {menu : B → E → Prop} {route : E → Option M} {step : M → V → V} {init : V} {pick : V → B}
  {a b q s r k : E} {x y z i w j l : S}

/-- Once a committed `act` event `d` and the sole repair event `r` have both occurred at a
`Running` cut `j`, every physical future `t` of `j` remains `Running`-reachable and satisfies
`good t d ∨ fixed t d`. Does not use `aftercare_forced`, `readyR`, or `readyK`, and allows
multiple `good` solutions. -/
theorem Serves.follow_through {act : E → Prop} {good fixed : S → E → Prop} {d : E} {v : V}
    (ok : Serves H (aftercare H act (fun e => e = r) good fixed) (fixedMenus menu) route step init pick)
    (ex : Exclusive H act) (hd : act d) (committed : H.seen j d)
    (spent : H.seen j r) (here : Running H menu route step init pick j v)
    {t : S} (path : D.Reach j t) :
    (∃ m, Running H menu route step init pick t m) ∧ (good t d ∨ fixed t d) := by
  have hreach : ∃ m, Running H menu route step init pick t m := by
    induction path with
    | refl => exact ⟨v, here⟩
    | tail hpre hstep ih =>
      rcases ih with ⟨m, hm⟩
      rcases (H.step_iff _ _).mp hstep with ⟨e, hnue, hseen⟩
      have hadd : AddsOne H e _ _ := ⟨hstep, hnue, (hseen e).mpr (Or.inr rfl)⟩
      have hfree : ¬(act e ∨ e = r) := by
        rintro (he | rfl)
        · exact Offer.empty ex ⟨he, _, hadd⟩ d ((H.reach_iff j _).mp hpre d committed) hd
        · exact hnue ((H.reach_iff j _).mp hpre e spent)
      have hmenu : menu (pick m) e := ok.free (_, m) hm e ⟨_, hadd⟩ hfree
      exact ⟨pushAt route step e m, Reach.tail hm (Or.inl ⟨e, hadd, hmenu, rfl⟩)⟩
  rcases hreach with ⟨m, hm⟩
  have hgood : good t d ∨ fixed t d := by
    apply Classical.byContradiction
    intro hbad
    have htd : H.seen t d := (H.reach_iff j t).mp path d committed
    have htr : H.seen t r := (H.reach_iff j t).mp path r spent
    have hneed : (aftercare H act (fun e => e = r) good fixed).need t :=
      Or.inr fun hset => hbad (hset d hd htd)
    cases ok.progress (t, m) hm with
    | hit hnot => exact hnot hneed
    | more hstep _ =>
      rcases hstep with ⟨⟨w', _⟩, e, hadd, _, hno, _⟩
      have hor : act e ∨ e = r := Classical.byContradiction hno
      rcases hor with he | rfl
      · exact Offer.empty ex ⟨he, w', hadd⟩ d htd hd
      · exact hadd.2.1 htr
  exact ⟨⟨m, hm⟩, hgood⟩

/-- Every physical future `t` of the repaired cut `j` in a `Redirection` witness remains
`Running`-reachable, preserves `b` and `s` while permanently excluding `a`, and either already
contains `k` or admits an immediate `Passes` step along `k` across every reachable memory at `t`.
Indefinite postponement, pure replay, and unbounded concurrent non-`k` activity are not ruled out. -/
theorem Redirection.persists
    (f : Redirection H menu route step init pick a b q s r k x y z i w j l)
    (ok : Serves H (dueFor H a b q s r k) (fixedMenus menu) route step init pick)
    (ex : Exclusive H (EitherAct a b)) (ne : a ≠ b)
    {t : S} (path : D.Reach j t) :
    (∃ m, Running H menu route step init pick t m) ∧
      H.seen t b ∧ H.seen t s ∧ ¬H.seen t a ∧
      (H.seen t k ∨ ∃ u, Passes H menu route step init pick t k u) := by
  rcases f.start with ⟨vx, hvx⟩
  have hvj : Running H menu route step init pick j
      (pushAt route step r (pushAt route step s (pushAt route step b (pushAt route step q vx)))) :=
    f.repair.next (f.late.next (f.reverse.2.next (f.report.next hvx)))
  have hwb : H.seen w b := (f.late.1.seen b).mpr (Or.inl f.reverse.2.1.2.2)
  have hjb : H.seen j b := (f.repair.1.seen b).mpr (Or.inl hwb)
  have hjs : H.seen j s := (f.repair.1.seen s).mpr (Or.inl f.late.1.2.2)
  have hjr : H.seen j r := f.repair.1.2.2
  have htb : H.seen t b := (H.reach_iff j t).mp path b hjb
  have hts : H.seen t s := (H.reach_iff j t).mp path s hjs
  have htr : H.seen t r := (H.reach_iff j t).mp path r hjr
  have hnta : ¬H.seen t a := fun hta =>
    ne (ex t a b (Or.inl rfl) (Or.inr rfl) hta htb)
  rcases ok.follow_through ex (Or.inr rfl) hjb hjr hvj path with ⟨hreach, hset⟩
  have hacc : access H k t b := hset.resolve_left fun hgood => by
    rcases hgood with ⟨hba, _⟩ | ⟨_, hdisp⟩
    · exact ne hba.symm
    · exact hdisp.2 hts
  have hk : H.seen t k ∨ ∃ u, Passes H menu route step init pick t k u := by
    rcases hacc with htk | ⟨u, hadd⟩
    · exact Or.inl htk
    · have hfreek : ¬(EitherAct a b k ∨ k = r) := by
        rintro (hkact | rfl)
        · exact Offer.empty ex ⟨hkact, u, hadd⟩ b htb (Or.inr rfl)
        · exact hadd.2.1 htr
      exact Or.inr ⟨u, hadd, ⟨u, hadd⟩, fun m hm => ok.free (t, m) hm k ⟨u, hadd⟩ hfreek⟩
  exact ⟨hreach, htb, hts, hnta, hk⟩

/-- At any physically terminal future `t` of the repaired cut `j` in a `Redirection` witness,
the downstream follow-up `k` must already have occurred. -/
theorem Redirection.terminal
    (f : Redirection H menu route step init pick a b q s r k x y z i w j l)
    (ok : Serves H (dueFor H a b q s r k) (fixedMenus menu) route step init pick)
    (ex : Exclusive H (EitherAct a b)) (ne : a ≠ b)
    {t : S} (path : D.Reach j t) (stop : ∀ z, ¬D.step t z) : H.seen t k := by
  rcases (f.persists ok ex ne path).2.2.2.2 with htk | ⟨u, hpass⟩
  · exact htk
  · exact False.elim (stop u hpass.1.1)

end Intrinsic.Repair.Receipt
