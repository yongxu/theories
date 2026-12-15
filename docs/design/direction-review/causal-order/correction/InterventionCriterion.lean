import AfterIntervention
import MenuCriterion

/-!
# InterventionCriterion: Exact Counted-Receipt Criterion for Single-Intervention Service

Under `Single H act K` and `Pass act menu`, characterizes fixed-menu live reactive service
`CanServe H K menu route` purely through `WorksAt H act K` on counted quiet-prefix receipt fibers:
- `Single.test` extracts `WorksAt` at every unspent reachable `(state, memory)` pair of a serving
  controller.
- `Single.bounded` lifts a serving controller to the padded summary `pad step init n ls` across
  every counted quiet-prefix fiber `(ls, n)`.
- `Single.from_observer` upgrades any repeat-tolerant quiet-prefix observer whose chosen menus
  satisfy `WorksAt` into full live service `Serves`.
- `Single.criterion` combines both directions into an exact iff characterization of `CanServe`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt.Intervention

open Intrinsic.System

universe u

private theorem sure_step {α : Type u} {T : System α} {P : α → Prop} {a : α}
    (h : Sure T P a) (hnp : ¬P a) : ∃ b, T.step a b := by
  cases h with
  | hit hp => exact False.elim (hnp hp)
  | more hstep _ => exact hstep

variable {S E M V : Type u} {D : System S} {B : Type}

private theorem unspent_root {H : Presentation D E} {act : E → Prop} :
    Unspent H act D.root :=
  fun d hd => False.elim (H.empty d hd)

private theorem unspent_step {H : Presentation D E} {act : E → Prop} {x y : S} {d : E}
    (fresh : Unspent H act x) (hadd : AddsOne H d x y) (hq : ¬act d) :
    Unspent H act y := by
  intro e he
  rcases (hadd.seen e).mp he with hxe | rfl
  · exact fresh e hxe
  · exact hq

variable {H : Presentation D E} {act : E → Prop} {K : Mandate S E} {menu : B → E → Prop}
  {route : E → Option M} {step : M → V → V} {init : V} {pick : V → B}
  {x y : S} {v : V}

/-- At any unspent reachable `(state, memory)` pair of a live serving controller, the selected menu
satisfies `WorksAt`. -/
theorem Single.test
    (one : Single H act K) (pass : Pass act menu)
    (ok : Serves H K (fixedMenus menu) route step init pick)
    (hx : Running H menu route step init pick x v) (fresh : Unspent H act x) :
    WorksAt H act K x (menu (pick v)) := by
  refine ⟨fun d hav hfree => ok.free (x, v) hx d hav hfree, ?_, ?_⟩
  · intro d hmd q hadd
    refine ⟨ok.safe (x, v) hx d q hadd hmd, fun hd => ?_⟩
    have hq : Running H menu route step init pick q (pushAt route step d v) :=
      Reach.tail hx (Or.inl ⟨d, hadd, hmd, rfl⟩)
    exact one.after pass ok hq (fun hun => hun d hadd.2.2 hd)
  · intro hneed
    rcases sure_step (ok.progress (x, v) hx) (fun hnot => hnot hneed) with
      ⟨⟨q, _⟩, d, hadd, hmd, hno, _⟩
    have hd : act d := Classical.byContradiction fun hna =>
      hno ((one.wait x fresh d q hadd).mpr hna)
    exact ⟨d, ⟨hd, q, hadd⟩, hmd⟩

/-- Every counted quiet-prefix state `x` in fiber `(ls, n)` is reachable at the padded summary
`pad step init n ls`, where the selected menu satisfies `WorksAt`. -/
theorem Single.bounded
    (one : Single H act K) (pass : Pass act menu)
    (ok : Serves H K (fixedMenus menu) route step init pick) (ls : List M) (n : Nat)
    {x : S} (hx : Counted H (quiet act) route x ls n) :
    Running H menu route step init pick x (pad step init n ls) ∧
      WorksAt H act K x (menu (pick (pad step init n ls))) := by
  let fits : S → V → Prop := fun p w =>
    Running H menu route step init pick p w ∧ Unspent H act p
  have hroot : fits D.root init := ⟨Reach.refl (D.root, init), unspent_root⟩
  have ho : Observer H (quiet act) route step fits := by
    refine ⟨⟨init, hroot⟩, ?_⟩
    intro _ w ⟨hrun, hfresh⟩ d _ hadd hq
    exact ⟨Reach.tail hrun (Or.inl ⟨d, hadd, pass (pick w) d hq, rfl⟩),
      unspent_step hfresh hadd hq⟩
  have hrep : Repeats H (pushAt route step) fits := by
    intro _ _ ⟨hrun, hfresh⟩ d hseen
    exact ⟨Reach.tail hrun (Or.inr ⟨d, hseen, rfl, rfl⟩), hfresh⟩
  rcases hx.pad_fits ho hrep hroot with ⟨hrun, hfresh⟩
  exact ⟨hrun, one.test pass ok hrun hfresh⟩

/-- Any repeat-tolerant quiet-prefix observer whose chosen menus satisfy `WorksAt` yields full live
reactive service `Serves`. -/
theorem Single.from_observer
    (one : Single H act K) (pass : Pass act menu)
    {fits : S → V → Prop} (root : fits D.root init)
    (read : Observer H (quiet act) route step fits)
    (rep : Repeats H (pushAt route step) fits)
    (valid : ∀ x v, fits x v → WorksAt H act K x (menu (pick v))) :
    Serves H K (fixedMenus menu) route step init pick := by
  have step_inv : ∀ {u w : S × V},
      ((Unspent H act u.1 ∧ fits u.1 u.2) ∨ (¬Unspent H act u.1 ∧ After H K u.1)) →
      (driven H (fixedMenus menu) route step init pick).step u w →
      (Unspent H act w.1 ∧ fits w.1 w.2) ∨ (¬Unspent H act w.1 ∧ After H K w.1) := by
    rintro ⟨p, w₁⟩ ⟨q, w₂⟩ ih hstep
    rcases hstep with ⟨d, hadd, hsup, hpush⟩ | ⟨d, hseen, heq, hpush⟩
    · rcases ih with ⟨hfresh, hfit⟩ | ⟨hspent, hafter⟩
      · by_cases hd : act d
        · exact Or.inr ⟨fun hun => hun d hadd.2.2 hd,
            ((valid p w₁ hfit).2.1 d hsup q hadd).2 hd⟩
        · cases hpush
          exact Or.inl ⟨unspent_step hfresh hadd hd, read.next p w₁ hfit d q hadd hd⟩
      · have hreach : D.Reach p q := Reach.tail (Reach.refl p) hadd.1
        exact Or.inr ⟨spent_later hspent hreach, hafter.later hreach⟩
    · cases heq
      cases hpush
      rcases ih with ⟨hfresh, hfit⟩ | ⟨hspent, hafter⟩
      · exact Or.inl ⟨hfresh, rep _ w₁ hfit d hseen⟩
      · exact Or.inr ⟨hspent, hafter⟩
  have inv : ∀ z, (driven H (fixedMenus menu) route step init pick).Reach (D.root, init) z →
      (Unspent H act z.1 ∧ fits z.1 z.2) ∨ (¬Unspent H act z.1 ∧ After H K z.1) := by
    intro z hz
    induction hz with
    | refl => exact Or.inl ⟨unspent_root, root⟩
    | tail _ hstep ih => exact step_inv ih hstep
  exact
    { free := by
        rintro ⟨p, w⟩ hz d hav hfree
        rcases inv (p, w) hz with ⟨_, hfit⟩ | ⟨hspent, _⟩
        · exact (valid p w hfit).1 d hav hfree
        · exact pass (pick w) d fun hd => hspent (Offer.empty one.ex ⟨hd, hav⟩)
      safe := by
        rintro ⟨p, w⟩ hz d q hadd hsup
        rcases inv (p, w) hz with ⟨_, hfit⟩ | ⟨_, hafter⟩
        · exact ((valid p w hfit).2.1 d hsup q hadd).1
        · exact (hafter p (Reach.refl p)).1 d q hadd
      progress := by
        rintro ⟨p, w⟩ hz
        rcases inv (p, w) hz with ⟨hfresh, hfit⟩ | ⟨hspent, hafter⟩
        · by_cases hneed : K.need p
          · rcases (valid p w hfit).2.2 hneed with ⟨d, ⟨hd, q, hadd⟩, hmd⟩
            refine Sure.more ?_ ?_
            · have hno : ¬K.optional d := fun hopt => (one.wait p hfresh d q hadd).mp hopt hd
              exact ⟨(q, pushAt route step d w), d, hadd, hmd, hno,
                Burst.same H route step q (pushAt route step d w)⟩
            · rintro ⟨q', _⟩ ⟨e, hadd', hme, hno', _⟩
              have he : act e := Classical.byContradiction fun hna =>
                hno' ((one.wait p hfresh e q' hadd').mpr hna)
              have hspent' : ¬Unspent H act q' := fun hun => hun e hadd'.2.2 he
              have hafter' : After H K q' := ((valid p w hfit).2.1 e hme q' hadd').2 he
              exact (one.post_iff pass hspent').mpr (hafter' q' (Reach.refl q')).2
          · exact Sure.hit hneed
        · exact (one.post_iff pass hspent).mpr (hafter p (Reach.refl p)).2 }

/-- Exact counted quiet-prefix receipt criterion for fixed-menu live service under `Single H act K`
and `Pass act menu`. Quantifier boundary: `CanServe` asks for one fixed-menu controller across all
runs, whereas the RHS picks a menu label `b` per `(ls, n)` uniformly over `Counted ... p ls n`.
Here `Single` + `Pass` excludes pre-intervention active probing and post-intervention control of
non-`act` events; `record` counts receipts including replays (giving only an upper bound on real
non-silent deliveries), `pad` may insert replays along the run, and the `←` controller uses
`Classical.choose` (non-algorithmic). -/
theorem Single.criterion
    (one : Single H act K) (pass : Pass act menu) :
    CanServe H K menu route ↔
      ∀ (ls : List M) (n : Nat), ∃ b, ∀ p, Counted H (quiet act) route p ls n → WorksAt H act K p (menu b) := by
  constructor
  · rintro ⟨W, st, st0, pk, ok⟩ ls n
    exact ⟨pk (pad st st0 n ls), fun _ hp => (one.bounded pass ok ls n hp).2⟩
  · intro h
    rcases measuring H (quiet act) route with ⟨hread, hrep⟩
    let choose : List M × Nat → B := fun q => Classical.choose (h q.1 q.2)
    have hroot : measured H (quiet act) route D.root ([], 0) := Counted.start
    refine ⟨List M × Nat, record, ([], 0), choose, ?_⟩
    refine one.from_observer pass hroot hread hrep ?_
    intro p q hpq
    exact Classical.choose_spec (h q.1 q.2) p hpq

end Intrinsic.Repair.Receipt.Intervention
