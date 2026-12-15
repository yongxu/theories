import OneRecovery
import RoutedStep
import ChoiceByReceipts

/-!
# AfterIntervention: Post-Intervention Behavior of Single-Shot Systems

For any system whose exclusive intervention class `act` can occur at most once (`Single`), once an
intervention has been spent (`¬Unspent H act x`), no further `act` event can ever occur along any
physical continuation. Whenever every fixed menu passes all non-`act` events (`Pass act menu`),
every post-intervention physical step is automatically admitted and controller-free:
- `After H K x` captures controller-free safety (`K.allow`) and active inevitability
  (`Sure (active H K (fun _ _ => True))`) across every physical continuation from `x`.
- `Single.post_iff` shows that once spent, `pulse` inevitability under any fixed-menu controller
  coincides with controller-free `active` inevitability.
- `Single.after` lifts live reactive service (`Serves`) at any reachable spent state to `After`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt.Intervention

open Intrinsic.System

universe u

variable {S E M V : Type u} {D : System S} {B : Type}

/-- Single-shot intervention mandate: `act` is mutually exclusive in `H`, and while unspent the
optional events at every causal step are exactly the non-`act` events. -/
structure Single (H : Presentation D E) (act : E → Prop) (K : Mandate S E) : Prop where
  ex : Exclusive H act
  wait : ∀ x, Unspent H act x → ∀ d y, AddsOne H d x y → (K.optional d ↔ ¬act d)

/-- Every menu in the family admits all non-`act` events. -/
def Pass (act : E → Prop) (menu : B → E → Prop) : Prop := ∀ b d, ¬act d → menu b d

/-- State-independent gate admitting exactly the non-`act` events. -/
def quiet (act : E → Prop) (_ : S) (d : E) : Prop := ¬act d

/-- Controller-free post-intervention correctness from `x`: every physically reachable continuation
obeys `K.allow` on all causal steps and satisfies `Sure` under unrestricted active steps. -/
def After (H : Presentation D E) (K : Mandate S E) (x : S) : Prop :=
  ∀ y, D.Reach x y →
    (∀ d z, AddsOne H d y z → K.allow y d z) ∧
    Sure (active H K (fun _ _ => True)) (fun z => ¬K.need z) y

/-- Admissibility of taking event `d` at `x`: every resulting step obeys `K.allow`, and if `d` is
an intervention (`act d`), the post-state satisfies controller-free `After`. -/
def Accept (H : Presentation D E) (act : E → Prop) (K : Mandate S E) (x : S) (d : E) : Prop :=
  ∀ y, AddsOne H d x y → K.allow x d y ∧ (act d → After H K y)

/-- Local sufficiency of menu `m` at `x`: it passes all available free events, every admitted event
is `Accept`, and whenever service is needed some offered intervention is admitted. -/
def WorksAt (H : Presentation D E) (act : E → Prop) (K : Mandate S E) (x : S) (m : E → Prop) : Prop :=
  (∀ d, Available H d x → K.free d → m d) ∧
  (∀ d, m d → Accept H act K x d) ∧
  (K.need x → ∃ d, Offer H act x d ∧ m d)

variable {H : Presentation D E} {act : E → Prop} {K : Mandate S E} {menu : B → E → Prop}
  {route : E → Option M} {step : M → V → V} {init : V} {pick : V → B}
  {x y : S} {v : V}

/-- `After` is preserved along any physical reachability step. -/
theorem After.later (h : After H K x) (r : D.Reach x y) : After H K y :=
  fun z hyz => h z (r.trans hyz)

/-- Once an `act` event has occurred, every physically reachable continuation remains spent. -/
theorem spent_later (hx : ¬Unspent H act x) (r : D.Reach x y) : ¬Unspent H act y := by
  intro hy
  apply hx
  intro d hxd
  exact hy d ((H.reach_iff x y).mp r d hxd)

/-- Under `Exclusive H act`, no causal step from a spent state can be an `act` event. -/
private theorem not_act_of_spent (ex : Exclusive H act)
    (spent : ¬Unspent H act x) {d : E} (hadd : AddsOne H d x y) : ¬act d := by
  intro hd
  exact spent (Offer.empty ex ⟨hd, y, hadd⟩)

/-- Once `act` is spent and every menu passes non-`act` events, `pulse` inevitability in the joint
system is equivalent to controller-free `active` inevitability in `H`. -/
theorem Single.post_iff
    (one : Single H act K) (pass : Pass act menu) (spent : ¬Unspent H act x) :
    Sure (pulse H K (fixedMenus menu) route step init pick) (fun w => ¬K.need w.1) (x, v) ↔
      Sure (active H K (fun _ _ => True)) (fun z => ¬K.need z) x := by
  have mp : ∀ w : S × V,
      Sure (pulse H K (fixedMenus menu) route step init pick) (fun z => ¬K.need z.1) w →
      ¬Unspent H act w.1 →
      Sure (active H K (fun _ _ => True)) (fun z => ¬K.need z) w.1 := by
    intro w hs
    induction hs with
    | hit hnot =>
      intro _
      exact Sure.hit hnot
    | more hstep _ ih =>
      intro hspent
      refine Sure.more ?_ ?_
      · rcases hstep with ⟨t, d, hadd, _, hno, _⟩
        exact ⟨t.1, d, hadd, trivial, hno⟩
      · intro z hz
        rcases hz with ⟨d, hadd, _, hno⟩
        have hna : ¬act d := not_act_of_spent one.ex hspent hadd
        exact ih (z, _)
          ⟨d, hadd, pass _ d hna, hno, Burst.same H route step z _⟩
          (spent_later hspent (Reach.ofStep hadd.1))
  have mpr : ∀ z : S,
      Sure (active H K (fun _ _ => True)) (fun u => ¬K.need u) z →
      ¬Unspent H act z →
      ∀ m : V, Sure (pulse H K (fixedMenus menu) route step init pick) (fun w => ¬K.need w.1) (z, m) := by
    intro z hs
    induction hs with
    | hit hnot =>
      intro _ _
      exact Sure.hit hnot
    | more hstep _ ih =>
      intro hspent m
      refine Sure.more ?_ ?_
      · rcases hstep with ⟨u, d, hadd, _, hno⟩
        have hna : ¬act d := not_act_of_spent one.ex hspent hadd
        have hmem : menu (pick m) d := pass (pick m) d hna
        exact ⟨(u, pushAt route step d m), d, hadd, hmem, hno,
          Burst.same H route step u (pushAt route step d m)⟩
      · rintro ⟨u, m'⟩ ⟨d, hadd, _, hno, _⟩
        exact ih u ⟨d, hadd, trivial, hno⟩ (spent_later hspent (Reach.ofStep hadd.1)) m'
  exact ⟨fun hs => mp (x, v) hs spent, fun hs => mpr x hs spent v⟩

/-- Under live service `Serves`, any reachable spent state satisfies controller-free `After`. -/
theorem Single.after
    (one : Single H act K) (pass : Pass act menu)
    (ok : Serves H K (fixedMenus menu) route step init pick)
    (hx : Running H menu route step init pick x v) (spent : ¬Unspent H act x) :
    After H K x := by
  have lift : ∀ y, D.Reach x y → ∃ m, Running H menu route step init pick y m := by
    intro y r
    induction r with
    | refl => exact ⟨v, hx⟩
    | tail hxu hstep ih =>
      rcases ih with ⟨m, hm⟩
      rcases (H.step_iff _ _).mp hstep with ⟨d, hnud, hseen⟩
      have hadd : AddsOne H d _ _ := ⟨hstep, hnud, (hseen d).mpr (Or.inr rfl)⟩
      have hspent : ¬Unspent H act _ := spent_later spent hxu
      have hmem : menu (pick m) d := pass (pick m) d (not_act_of_spent one.ex hspent hadd)
      exact ⟨pushAt route step d m, Reach.tail hm (Or.inl ⟨d, hadd, hmem, rfl⟩)⟩
  intro y hy
  rcases lift y hy with ⟨m, hm⟩
  have hspent : ¬Unspent H act y := spent_later spent hy
  refine ⟨?_, ?_⟩
  · intro d z hadd
    have hmem : menu (pick m) d := pass (pick m) d (not_act_of_spent one.ex hspent hadd)
    exact ok.safe (y, m) hm d z hadd hmem
  · exact (Single.post_iff one pass hspent).mp (ok.progress (y, m) hm)

end Intrinsic.Repair.Receipt.Intervention
