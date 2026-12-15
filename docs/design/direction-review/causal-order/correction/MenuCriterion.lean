import MenuViability
import FirstPolicy

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt

open Intrinsic.System

universe u

variable {S E V W M : Type u} {D : System S} {B : Type}

/-- Project a joint `(state, memory)` pair along a memory homomorphism `f : W → V`. -/
private def lift (f : W → V) (z : S × W) : S × V :=
  (z.1, f z.2)

/-- Memory homomorphisms commute with routed receipt updates `pushAt`. -/
private theorem pushAt_map {route : E → Option M} {step : M → V → V} {push : M → W → W}
    {f : W → V} (map : ∀ m w, f (push m w) = step m (f w)) (d : E) (w : W) :
    f (pushAt route push d w) = pushAt route step d (f w) := by
  cases hrd : route d with
  | none =>
    simp only [pushAt, hrd]
  | some m =>
    simp only [pushAt, hrd]
    exact map m w

/-- Memory homomorphisms preserve finite replay reachability `Echoes`. -/
private theorem echoes_map {step : M → V → V} {push : M → W → W} {f : W → V}
    (map : ∀ m w, f (push m w) = step m (f w)) {ls : List M} {w₁ w₂ : W}
    (hech : Echoes push ls w₁ w₂) :
    Echoes step ls (f w₁) (f w₂) := by
  induction hech with
  | same => exact Echoes.same _
  | add _ hm ih =>
    rw [map]
    exact Echoes.add ih hm

/-- Memory homomorphisms preserve finite replay bursts `Burst`. -/
private theorem burst_map {H : Presentation D E} {route : E → Option M}
    {step : M → V → V} {push : M → W → W} {f : W → V}
    (map : ∀ m w, f (push m w) = step m (f w)) {x : S} {w₁ w₂ : W}
    (hb : Burst H route push x w₁ w₂) :
    Burst H route step x (f w₁) (f w₂) := by
  rcases hb with ⟨ls, hseen, hech⟩
  exact ⟨ls, hseen, echoes_map map hech⟩

/-- Every reachable state of the pulled-back `driven` run projects along `lift f` to a reachable
state of the target controller. -/
private theorem reach_map
    {H : Presentation D E} {supply : B → S → E → Prop}
    {route : E → Option M} {step : M → V → V} {init : V} {pick : V → B}
    {push : M → W → W} {start : W}
    {f : W → V} (base : f start = init) (map : ∀ m w, f (push m w) = step m (f w))
    {z : S × W}
    (hr : (driven H supply route push start (pick ∘ f)).Reach (D.root, start) z) :
    (driven H supply route step init pick).Reach (D.root, init) (lift f z) := by
  induction hr with
  | refl =>
    change (driven H supply route step init pick).Reach (D.root, init) (D.root, f start)
    rw [base]
    exact Reach.refl (D.root, init)
  | tail _ hstep ih =>
    rcases hstep with ⟨d, hadd, hsup, hpush⟩ | ⟨d, hseen, hx, hpush⟩
    · exact Reach.tail ih (Or.inl ⟨d, hadd, hsup, (congrArg f hpush).trans (pushAt_map map d _)⟩)
    · exact Reach.tail ih (Or.inr ⟨d, hseen, hx, (congrArg f hpush).trans (pushAt_map map d _)⟩)

/-- Every active `pulse` step of the pulled-back run projects along `lift f` to an active `pulse`
step of the target controller. -/
private theorem pulse_map
    {H : Presentation D E} {K : Mandate S E} {supply : B → S → E → Prop}
    {route : E → Option M} {step : M → V → V} {init : V} {pick : V → B}
    {push : M → W → W} {start : W}
    {f : W → V} (map : ∀ m w, f (push m w) = step m (f w))
    {z w : S × W}
    (hp : (pulse H K supply route push start (pick ∘ f)).step z w) :
    (pulse H K supply route step init pick).step (lift f z) (lift f w) := by
  rcases hp with ⟨d, hadd, hsup, hno, hburst⟩
  refine ⟨d, hadd, hsup, hno, ?_⟩
  have hb : Burst H route step w.1 (f (pushAt route push d z.2)) (f w.2) :=
    burst_map map hburst
  rw [pushAt_map map d z.2] at hb
  exact hb

/-- Pull `Sure` active progress back along a memory homomorphism `f : W → V`. -/
private theorem pullback_sure
    {H : Presentation D E} {K : Mandate S E} {supply : B → S → E → Prop}
    {route : E → Option M} {step : M → V → V} {init : V} {pick : V → B}
    {push : M → W → W} {start : W}
    {f : W → V} (map : ∀ m w, f (push m w) = step m (f w))
    {u : S × V}
    (hu : Sure (pulse H K supply route step init pick) (fun w => ¬K.need w.1) u) :
    ∀ z : S × W, lift f z = u →
      Sure (pulse H K supply route push start (pick ∘ f)) (fun w => ¬K.need w.1) z := by
  induction hu with
  | hit hdone =>
    intro z heq
    subst heq
    exact Sure.hit hdone
  | more hstep _ ih =>
    intro z heq
    subst heq
    refine Sure.more ?_ ?_
    · rcases hstep with ⟨y, d, hadd, hsup, hno, _⟩
      exact ⟨(y.1, pushAt route push d z.2), d, hadd, hsup, hno,
        Burst.same H route push y.1 (pushAt route push d z.2)⟩
    · intro w hp
      exact ih (lift f w) (pulse_map map hp) w rfl

/-- Pullback of live reactive service `Serves` along an arbitrary memory homomorphism
`f : W → V` sending `start` to `init` and intertwining `push` with `step`. -/
theorem Serves.pullback
    {H : Presentation D E} {K : Mandate S E} {supply : B → S → E → Prop}
    {route : E → Option M} {step : M → V → V} {init : V} {pick : V → B}
    {push : M → W → W} {start : W}
    (ok : Serves H K supply route step init pick)
    (f : W → V) (base : f start = init) (map : ∀ m w, f (push m w) = step m (f w)) :
    Serves H K supply route push start (pick ∘ f) :=
  { free := fun z hz d hav hfree =>
      ok.free (lift f z) (reach_map base map hz) d hav hfree
    safe := fun z hz d y hadd hsup =>
      ok.safe (lift f z) (reach_map base map hz) d y hadd hsup
    progress := fun z hz =>
      pullback_sure map (ok.progress (lift f z) (reach_map base map hz)) z rfl }

/-- Intrinsic existence of a fixed-menu live serving controller over arbitrary receipt memory,
without any pre-installed target gate `goal` and with menu choices depending solely on receipt
memory rather than the hidden physical state `S`. -/
def CanServe (H : Presentation D E) (K : Mandate S E) (menu : B → E → Prop)
    (route : E → Option M) : Prop :=
  ∃ (V : Type u) (step : M → V → V) (init : V) (pick : V → B),
    Serves H K (fixedMenus menu) route step init pick

/-- Complete intrinsic criterion for arbitrary-memory fixed-menu live service over any routed
receipt stream: some controller serves `K` via `fixedMenus menu` iff the raw receipt-history
memory `(List.cons, [])` admits a `ViableMenus` certificate `(Z, lt)`. The raw receipt history
space `List M` is in general infinite, the certificate is a non-algorithmic existence criterion
(not a synthesis procedure), and menus are selected solely from receipt memory without reading
the hidden state `S`. -/
theorem can_serve_iff
    {H : Presentation D E} {K : Mandate S E} {menu : B → E → Prop} {route : E → Option M} :
    CanServe H K menu route ↔
      ∃ Z lt, ViableMenus H K menu route List.cons [] Z lt := by
  constructor
  · rintro ⟨V, step, init, pick, ok⟩
    have hcons :
        Serves H K (fixedMenus menu) route (@List.cons M) [] (pick ∘ List.foldr step init) :=
      ok.pullback (List.foldr step init) rfl (fun _ _ => rfl)
    exact (viable_menus_iff (H := H) (K := K) (menu := menu) (route := route)
      (step := @List.cons M) (init := [])).mp ⟨pick ∘ List.foldr step init, hcons⟩
  · intro hv
    rcases (viable_menus_iff (H := H) (K := K) (menu := menu) (route := route)
      (step := @List.cons M) (init := [])).mpr hv with ⟨pick, ok⟩
    exact ⟨List M, @List.cons M, [], pick, ok⟩

/-- Complete intrinsic criterion for recoverable fixed-menu live service: some recoverable
controller serves `K` via `fixedMenus menu` iff first-receipt memory `(learn, [])` admits a
`ViableMenus` certificate `(Z, lt)`. First-receipt history `List M` can still be infinite when
`M` is infinite, the certificate is non-algorithmic, and menu selection depends only on receipt
memory without accessing the hidden state `S`. -/
theorem recoverable_menu_iff
    {H : Presentation D E} {K : Mandate S E} {menu : B → E → Prop} {route : E → Option M} :
    (∃ (V : Type u) (step : M → V → V) (init : V) (pick : V → B),
      Recoverable step ∧ Serves H K (fixedMenus menu) route step init pick) ↔
      ∃ Z lt, ViableMenus H K menu route learn [] Z lt :=
  (recoverable_iff (H := H) (K := K) (supply := fixedMenus menu) (route := route)).trans
    (viable_menus_iff (H := H) (K := K) (menu := menu) (route := route)
      (step := @learn M) (init := []))

end Intrinsic.Repair.Receipt
