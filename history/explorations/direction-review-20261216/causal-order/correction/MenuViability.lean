import LiveService

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt

open Intrinsic.System

universe u

variable {S E V M : Type u} {D : System S} {B : Type}

/-- State-independent supply adapter built from a fixed catalog `menu`: the offered events depend
only on the chosen menu label `b : B`, never on the hidden physical state. -/
def fixedMenus (menu : B → E → Prop) (b : B) (_ : S) (d : E) : Prop := menu b d

/-- Local suitability of menu `b` at receipt memory `v` relative to viability certificate `(Z, lt)`:
the menu `b` is chosen purely from `v`, while the physical state `x` is quantified only to verify
the certificate across every reachable pair `(x, v)` in `Z`. -/
def Suitable (H : Presentation D E) (K : Mandate S E) (menu : B → E → Prop)
    (route : E → Option M) (step : M → V → V)
    (Z : S × V → Prop) (lt : S × V → S × V → Prop) (v : V) (b : B) : Prop :=
  ∀ x, Z (x, v) →
    (∀ d, Available H d x → K.free d → menu b d) ∧
    (K.need x → ∃ d y, AddsOne H d x y ∧ menu b d ∧ ¬K.optional d) ∧
    (∀ d y, AddsOne H d x y → menu b d → K.allow x d y ∧ Z (y, pushAt route step d v) ∧
      (K.need x → ¬K.optional d → K.need y →
        ∀ w, Burst H route step y (pushAt route step d v) w → lt (y, w) (x, v)))

/-- Joint viability certificate `(Z, lt)` for live reactive service under fixed menus without a
pre-installed gate: `Z` contains `(D.root, init)` and is closed under finite replay bursts, `lt` is
well-founded, and every receipt memory `v` admits a single suitable menu `b` (chosen only from `v`;
physical states are used solely to check the certificate). -/
structure ViableMenus (H : Presentation D E) (K : Mandate S E) (menu : B → E → Prop)
    (route : E → Option M) (step : M → V → V) (init : V)
    (Z : S × V → Prop) (lt : S × V → S × V → Prop) : Prop where
  start : Z (D.root, init)
  descend : WellFounded lt
  echo : ∀ x v w, Z (x, v) → Burst H route step x v w → Z (x, w)
  choose : ∀ v, ∃ b, Suitable H K menu route step Z lt v b

/-- Canonical pulse-descent relation on reachable `(state, memory)` pairs that still need service. -/
private def pulseLt (H : Presentation D E) (K : Mandate S E) (menu : B → E → Prop)
    (route : E → Option M) (step : M → V → V) (init : V) (pick : V → B)
    (y x : S × V) : Prop :=
  (driven H (fixedMenus menu) route step init pick).Reach (D.root, init) x ∧
    K.need x.1 ∧
    (pulse H K (fixedMenus menu) route step init pick).step x y ∧
    K.need y.1

/-- Well-founded inevitability of `¬K.need` under `pulse` yields `Acc` for `pulseLt`. -/
private theorem acc_of_sure_pulse
    {H : Presentation D E} {K : Mandate S E} {menu : B → E → Prop}
    {route : E → Option M} {step : M → V → V} {init : V} {pick : V → B}
    {z : S × V}
    (hs : Sure (pulse H K (fixedMenus menu) route step init pick) (fun w => ¬K.need w.1) z) :
    Acc (pulseLt H K menu route step init pick) z := by
  induction hs with
  | hit hnot =>
    apply Acc.intro
    rintro _ ⟨_, hnx, _⟩
    exact False.elim (hnot hnx)
  | more _ _ ih =>
    apply Acc.intro
    rintro y ⟨_, _, hstep, _⟩
    exact ih y hstep

/-- Every live fixed-menu service induces a well-founded `pulseLt` order on `S × V`. -/
private theorem wf_of_serves
    {H : Presentation D E} {K : Mandate S E} {menu : B → E → Prop}
    {route : E → Option M} {step : M → V → V} {init : V} {pick : V → B}
    (ok : Serves H K (fixedMenus menu) route step init pick) :
    WellFounded (pulseLt H K menu route step init pick) := by
  refine WellFounded.intro fun z => ?_
  by_cases hz : (driven H (fixedMenus menu) route step init pick).Reach (D.root, init) z
  · exact acc_of_sure_pulse (ok.progress z hz)
  · apply Acc.intro
    rintro _ ⟨hreach, _⟩
    exact False.elim (hz hreach)

/-- Forward direction: a serving selector `pick : V → B` produces a `ViableMenus` certificate
with `Z` equal to exact `driven`-reachability and `lt := pulseLt`. -/
private theorem viable_of_serves
    {H : Presentation D E} {K : Mandate S E} {menu : B → E → Prop}
    {route : E → Option M} {step : M → V → V} {init : V} {pick : V → B}
    (ok : Serves H K (fixedMenus menu) route step init pick) :
    ViableMenus H K menu route step init
      ((driven H (fixedMenus menu) route step init pick).Reach (D.root, init))
      (pulseLt H K menu route step init pick) := by
  refine
    { start := Reach.refl (D.root, init)
      descend := wf_of_serves ok
      echo := fun _ _ _ hz hb => Burst.reach hb hz
      choose := fun v => ⟨pick v, ?_⟩ }
  intro x hx
  refine ⟨?_, ?_, ?_⟩
  · intro d hav hfree
    exact ok.free (x, v) hx d hav hfree
  · intro hnx
    cases ok.progress (x, v) hx with
    | hit hnot => exact False.elim (hnot hnx)
    | more hstep _ =>
      rcases hstep with ⟨⟨y, _⟩, d, hadd, hmenu, hno, _⟩
      exact ⟨d, y, hadd, hmenu, hno⟩
  · intro d y hadd hmenu
    refine ⟨ok.safe (x, v) hx d y hadd hmenu,
      Reach.tail hx (Or.inl ⟨d, hadd, hmenu, rfl⟩),
      fun hnx hno hny w hburst => ⟨hx, hnx, ⟨d, hadd, hmenu, hno, hburst⟩, hny⟩⟩

/-- Replaying one already seen event `d` through `pushAt` forms a finite replay `Burst`. -/
private theorem burst_pushAt (H : Presentation D E) (route : E → Option M) (step : M → V → V)
    {x : S} {d : E} (hseen : H.seen x d) (v : V) :
    Burst H route step x v (pushAt route step d v) := by
  cases hrd : route d with
  | none =>
    simp only [pushAt, hrd]
    exact Burst.same H route step x v
  | some m =>
    simp only [pushAt, hrd]
    refine ⟨[m], ?_, Echoes.add (Echoes.same v) (List.mem_cons.mpr (Or.inl rfl))⟩
    intro m' hm'
    rcases List.mem_cons.mp hm' with rfl | hnil
    · exact ⟨d, hseen, hrd⟩
    · cases hnil

/-- Any selector choosing a `Suitable` menu for each memory `v` keeps all `driven`-reachable
pairs inside the certificate invariant `Z`. -/
private theorem reach_mem_of_suitable
    {H : Presentation D E} {K : Mandate S E} {menu : B → E → Prop}
    {route : E → Option M} {step : M → V → V} {init : V}
    {Z : S × V → Prop} {lt : S × V → S × V → Prop} {pick : V → B}
    (hstart : Z (D.root, init))
    (hecho : ∀ x v w, Z (x, v) → Burst H route step x v w → Z (x, w))
    (hsuit : ∀ v, Suitable H K menu route step Z lt v (pick v))
    {z : S × V}
    (hz : (driven H (fixedMenus menu) route step init pick).Reach (D.root, init) z) :
    Z (z.1, z.2) := by
  induction hz with
  | refl => exact hstart
  | tail _ hstep ih =>
    rcases hstep with ⟨d, hadd, hmenu, hv⟩ | ⟨_, hseen, hx, hv⟩
    · rw [hv]
      exact ((hsuit _ _ ih).2.2 d _ hadd hmenu).2.1
    · rw [hx, hv]
      exact hecho _ _ _ ih (burst_pushAt H route step hseen _)

/-- Well-founded induction on `lt` turns a `Suitable` menu selector into `Sure` pulse progress
from every pair in `Z`. -/
private theorem sure_of_suitable
    {H : Presentation D E} {K : Mandate S E} {menu : B → E → Prop}
    {route : E → Option M} {step : M → V → V} {init : V}
    {Z : S × V → Prop} {lt : S × V → S × V → Prop} {pick : V → B}
    (hdesc : WellFounded lt)
    (hecho : ∀ x v w, Z (x, v) → Burst H route step x v w → Z (x, w))
    (hsuit : ∀ v, Suitable H K menu route step Z lt v (pick v))
    {z : S × V} (hz : Z z) :
    Sure (pulse H K (fixedMenus menu) route step init pick) (fun w => ¬K.need w.1) z := by
  revert hz
  refine hdesc.induction (C := fun t => Z t →
    Sure (pulse H K (fixedMenus menu) route step init pick) (fun w => ¬K.need w.1) t) z ?_
  rintro ⟨x, v⟩ ih hxv
  by_cases hnx : K.need x
  · have hs := hsuit v x hxv
    rcases hs.2.1 hnx with ⟨d, y, hadd, hmenu, hno⟩
    refine Sure.more
      ⟨(y, pushAt route step d v), d, hadd, hmenu, hno,
        Burst.same H route step y (pushAt route step d v)⟩ ?_
    rintro ⟨y', w⟩ ⟨d', hadd', hmenu', hno', hburst⟩
    have hstep := hs.2.2 d' y' hadd' hmenu'
    have hyw : Z (y', w) := hecho y' (pushAt route step d' v) w hstep.2.1 hburst
    by_cases hny' : K.need y'
    · exact ih (y', w) (hstep.2.2 hnx hno' hny' w hburst) hyw
    · exact Sure.hit hny'
  · exact Sure.hit hnx

/-- Reverse direction: selecting one suitable menu per receipt memory `v` from `hv.choose` yields
a live reactive fixed-menu service `Serves`. -/
private theorem serves_of_viable
    {H : Presentation D E} {K : Mandate S E} {menu : B → E → Prop}
    {route : E → Option M} {step : M → V → V} {init : V}
    {Z : S × V → Prop} {lt : S × V → S × V → Prop}
    (hv : ViableMenus H K menu route step init Z lt) :
    ∃ pick, Serves H K (fixedMenus menu) route step init pick := by
  let pick : V → B := fun v => Classical.choose (hv.choose v)
  have hsuit : ∀ v, Suitable H K menu route step Z lt v (pick v) :=
    fun v => Classical.choose_spec (hv.choose v)
  have hreach : ∀ {z : S × V},
      (driven H (fixedMenus menu) route step init pick).Reach (D.root, init) z → Z z :=
    fun hz => reach_mem_of_suitable hv.start hv.echo hsuit hz
  refine ⟨pick, ?_⟩
  exact
    { free := fun z hz d hav hfree => (hsuit z.2 z.1 (hreach hz)).1 d hav hfree
      safe := fun z hz d y hadd hmenu => ((hsuit z.2 z.1 (hreach hz)).2.2 d y hadd hmenu).1
      progress := fun z hz => sure_of_suitable hv.descend hv.echo hsuit (hreach hz) }

/-- Exact viability characterization for strict fixed-menu live service without a pre-installed
gate: a memory-only menu selector `pick : V → B` serves `K` iff there exists a replay-closed
certificate `(Z, lt)` admitting a suitable menu for every receipt memory `v`. -/
theorem viable_menus_iff {H : Presentation D E} {K : Mandate S E} {menu : B → E → Prop}
    {route : E → Option M} {step : M → V → V} {init : V} :
    (∃ pick, Serves H K (fixedMenus menu) route step init pick) ↔
      ∃ Z lt, ViableMenus H K menu route step init Z lt := by
  constructor
  · rintro ⟨_, ok⟩
    exact ⟨_, _, viable_of_serves ok⟩
  · rintro ⟨_, _, hv⟩
    exact serves_of_viable hv

end Intrinsic.Repair.Receipt
