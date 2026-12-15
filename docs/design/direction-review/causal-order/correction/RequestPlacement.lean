import RequestSignal
import RequestConflict
import RequestProgram

/-!
# RequestPlacement: Exact Sensor-Placement Classifications for Live Request Service

Completes the classification of `Feasible H q k T M` without assuming external fairness.
Here `Feasible H q k T M` is an existential criterion: it allows freely choosing a `T`-wired
routing into `M` (where the message alphabet `M` may be empty) together with any fixed-menu
online controller serving `due H q k`:
- `ordered_of_fixed`: any live fixed-menu service whose reachable memories pick equivalent menus
  forces `Ordered H q k`.
- `silent_iff`: silent service (`T = fun _ => False`) is feasible iff `Compatible H q k ∧ Ordered H q k`.
- `compatible_iff`: under `Compatible H q k`, `T`-wired service over `M` is feasible iff
  `Ordered H q k` or `M` is nonempty and `T` contains some `Relay H q k f`.
- `only_request_iff`: wiring only `q` (`T = fun d => d = q`) is feasible iff
  `Compatible H q k ∧ (Ordered H q k ∨ Nonempty M)`.
- `fixed_service_iff`: a single fixed menu (`Unit`-indexed) serves `due H q k` over `M` iff
  `Compatible H q k ∧ Ordered H q k`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt.Request

open Intrinsic.System

variable {S E : Type} {D : System S} {H : Presentation D E} {T : E → Prop} {q k : E}

section

variable {M V : Type}

/-- If all memories pick equivalent menus, live fixed-menu service for `due H q k` forces
`Ordered H q k`. -/
theorem ordered_of_fixed {B : Type} {menu : B → E → Prop} {route : E → Option M}
    {step : M → V → V} {init : V} {pick : V → B}
    (ok : Serves H (due H q k) (fixedMenus menu) route step init pick)
    (fixed : ∀ u v d, menu (pick u) d ↔ menu (pick v) d) :
    Ordered H q k := by
  have freeQ : Unspent H (Work H q k) (H.origin q) :=
    fun _ hd hw => hw.2 hd
  have hallWork : ∀ d, Work H q k d → ∀ v, menu (pick v) d := by
    intro d hd v
    rcases (require_work ok freeQ hd).2 with ⟨u, hmu⟩
    exact (fixed u v d).mp hmu
  have hall : ∀ x : S, ∃ v, Running H menu route step init pick x v := by
    intro x
    have hreach : D.Reach D.root x := H.laws.rooted x
    induction hreach with
    | refl =>
      exact ⟨init, Reach.refl (D.root, init)⟩
    | @tail a b _ hstep ih =>
      rcases ih with ⟨v, hv⟩
      rcases (H.step_iff a b).mp hstep with ⟨e, hnae, hseenb⟩
      have hadd : AddsOne H e a b := ⟨hstep, hnae, (hseenb e).mpr (Or.inr rfl)⟩
      have hmenu : menu (pick v) e := by
        by_cases hwe : Work H q k e
        · exact hallWork e hwe v
        · exact ok.free (a, v) hv e ⟨b, hadd⟩ hwe
      exact ⟨pushAt route step e v, Reach.tail hv (Or.inl ⟨e, hadd, hmenu, rfl⟩)⟩
  intro d hd
  apply Classical.byContradiction
  intro hnqd
  rcases just_before H d with ⟨x, hx, hadd⟩
  rcases hall x with ⟨v, hv⟩
  have hnxq : ¬H.seen x q := fun hxq => hnqd ((hx q).mp hxq)
  exact ok.safe (x, v) hv d (H.origin d) hadd (hallWork d hd v) hd (Or.inl hnxq)

/-- Silent live service (`T = fun _ => False`) is feasible over `M` (possibly empty) iff
`Compatible H q k` and `Ordered H q k` hold. -/
theorem silent_iff :
    Feasible H q k (fun _ => False) M ↔ Compatible H q k ∧ Ordered H q k := by
  constructor
  · rintro ⟨_, _, _, _, _, _, _, hwire, ok⟩
    have hcompat : Compatible H q k :=
      compatible_of_old ok fun d _ m hm => False.elim (hwire d m hm)
    have hord : Ordered H q k := by
      apply Classical.byContradiction
      intro hnonord
      rcases signal_necessary ok hnonord with ⟨f, _, m, hrf⟩
      exact hwire f m hrf
    exact ⟨hcompat, hord⟩
  · rintro ⟨hcompat, hord⟩
    exact ⟨Unit, Unit, fun _ _ => True, fun _ => none, fun _ v => v, (), fun _ => (),
      (fun _ _ hm => by cases hm), hord.silent hcompat (fun _ => none)⟩

open Classical in
/-- Under `Compatible H q k`, `T`-wired live service over `M` (possibly empty) is feasible iff
`Work H q k` is already `Ordered H q k` or `M` is nonempty and `T` contains a `Relay H q k f`. -/
theorem compatible_iff (joint : Compatible H q k) :
    Feasible H q k T M ↔ Ordered H q k ∨ (Nonempty M ∧ ∃ f, T f ∧ Relay H q k f) := by
  constructor
  · rintro ⟨_, _, _, _, _, _, _, hwire, ok⟩
    by_cases hord : Ordered H q k
    · exact Or.inl hord
    · rcases signal_necessary ok hord with ⟨f, hrelay, m, hrf⟩
      exact Or.inr ⟨⟨m⟩, f, hwire f m hrf, hrelay⟩
  · rintro (hord | ⟨⟨m⟩, f, htf, hrelay⟩)
    · exact ⟨Unit, Unit, fun _ _ => True, fun _ => none, fun _ v => v, (), fun _ => (),
        (fun _ _ hm => by cases hm), hord.silent joint (fun _ => none)⟩
    · let route : E → Option M := fun d => if d = f then some m else none
      have hwire : Wired T route := by
        intro d m' hm'
        by_cases hdf : d = f
        · rw [hdf]
          exact htf
        · dsimp only [route] at hm'
          rw [if_neg hdf] at hm'
          cases hm'
      have htrig : route f = some m := by
        dsimp only [route]
        exact if_pos rfl
      have htrust : ∀ d, route d = some m → Cone H q d := by
        intro d hd
        by_cases hdf : d = f
        · rw [hdf]
          rcases hrelay with rfl | ⟨_, hqf, _⟩
          · exact Or.inl rfl
          · exact Or.inr hqf
        · dsimp only [route] at hd
          rw [if_neg hdf] at hd
          cases hd
      exact ⟨Bool, Option Unit, two H q k, route, latch m, none, Option.isSome,
        hwire, hrelay.serves joint htrig htrust⟩

/-- Wiring only the arrival `q` is feasible over `M` (possibly empty) iff `Compatible H q k` holds
and either `Ordered H q k` holds or `M` is nonempty. -/
theorem only_request_iff :
    Feasible H q k (fun d => d = q) M ↔ Compatible H q k ∧ (Ordered H q k ∨ Nonempty M) := by
  constructor
  · intro hfeas
    have hcompat : Compatible H q k := by
      rcases hfeas with ⟨_, _, _, _, _, _, _, hwire, ok⟩
      refine compatible_of_old ok fun d hd m hm => ?_
      have hdq : d = q := hwire d m hm
      rw [hdq] at hd
      exact False.elim (hd.2 (H.seen_origin_self q))
    refine ⟨hcompat, ?_⟩
    rcases (compatible_iff hcompat).mp hfeas with hord | ⟨hM, _⟩
    · exact Or.inl hord
    · exact Or.inr hM
  · rintro ⟨hcompat, hord | hM⟩
    · exact (compatible_iff hcompat).mpr (Or.inl hord)
    · exact (compatible_iff hcompat).mpr (Or.inr ⟨hM, q, rfl, Or.inl rfl⟩)

end

/-- A single constant (`Unit`-indexed) menu serves `due H q k` over `M` (possibly empty) iff
`Compatible H q k` and `Ordered H q k` hold. -/
theorem fixed_service_iff (M : Type) :
    (∃ (V : Type) (menu : Unit → E → Prop) (route : E → Option M) (step : M → V → V) (init : V),
      Serves H (due H q k) (fixedMenus menu) route step init (fun _ => ())) ↔
      Compatible H q k ∧ Ordered H q k := by
  constructor
  · rintro ⟨V, menu, route, step, init, ok⟩
    have hfixed : ∀ (u v : V) (d : E), menu ((fun _ => ()) u) d ↔ menu ((fun _ => ()) v) d :=
      fun _ _ _ => Iff.rfl
    exact ⟨compatible_of_fixed ok hfixed, ordered_of_fixed ok hfixed⟩
  · rintro ⟨hcompat, hord⟩
    exact ⟨Unit, fun _ _ => True, fun _ => none, fun _ v => v, (),
      hord.silent hcompat (fun _ => none)⟩

end Intrinsic.Repair.Receipt.Request
