import RequestWindow

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E : Type u} {D : System S} {H : Presentation D E} {d : E} {x y z t : S}

/-- Adding the same event `d` at both ends preserves and reflects reachability. -/
theorem AddsOne.cancel (hx : AddsOne H d x z) (hy : AddsOne H d y t) :
    D.Reach z t ↔ D.Reach x y := by
  rw [H.reach_iff z t, H.reach_iff x y]
  constructor
  · intro hzt e hxe
    rcases (hy.seen e).mp (hzt e ((hx.seen e).mpr (Or.inl hxe))) with hye | rfl
    · exact hye
    · exact False.elim (hx.2.1 hxe)
  · intro hxy e hze
    rcases (hx.seen e).mp hze with hxe | rfl
    · exact (hy.seen e).mpr (Or.inl (hxy e hxe))
    · exact hy.2.2

/-- Order-convexity of a state predicate `P` restricted to `domain` under `D.Reach`. -/
def ConvexOn (D : System S) (domain P : S → Prop) : Prop :=
  ∀ ⦃x y z⦄, domain x → domain y → domain z → D.Reach x y → D.Reach y z → P x → P z → P y

/-- State `j` lies between some lower-bound history in `L` and some upper-bound history in `U`.
Here `L` and `U` are externally supplied full-history conditions; this definition imposes no
simplicity bound on `L, U` and does not mean targets are generated automatically. -/
def Span (D : System S) (L U : S → Prop) (j : S) : Prop :=
  (∃ l, L l ∧ D.Reach l j) ∧ ∃ t, D.Reach j t ∧ U t

/-- Every reachability span `Span D L U` is order-convex on the entire state space. -/
theorem span_convex (D : System S) (L U : S → Prop) :
    ConvexOn D (fun _ => True) (Span D L U) := by
  intro x y z _ _ _ hxy hyz hx hz
  rcases hx.1 with ⟨l, hL, hlx⟩
  rcases hz.2 with ⟨u, hzu, hU⟩
  exact ⟨⟨l, hL, hlx.trans hxy⟩, ⟨u, hyz.trans hzu, hU⟩⟩

/-- On states satisfying `ok` where `d` is available, a pre-step predicate `P` is equivalent
to some post-`d` reachability span `Span D L U` iff `P` is order-convex on `ok ∧ Available H d`.
The existential witnesses `L, U` are arbitrary externally supplied full-history conditions:
convexity characterizes representability as a span without bounding the complexity of `L, U`
or implying that such targets are automatically generated. -/
theorem after_iff_convex (H : Presentation D E) (d : E) (ok P : S → Prop) :
    (∃ L U, ∀ x j, ok x → AddsOne H d x j → (P x ↔ Span D L U j)) ↔
    ConvexOn D (fun x => ok x ∧ Available H d x) P := by
  constructor
  · rintro ⟨L, U, hLU⟩ x y z ⟨hokx, jx, hjx⟩ ⟨hoky, jy, hjy⟩ ⟨hokz, jz, hjz⟩ hxy hyz hPx hPz
    have hjx' : AddsOne H d x jx := hjx
    have hjy' : AddsOne H d y jy := hjy
    have hjz' : AddsOne H d z jz := hjz
    exact (hLU y jy hoky hjy').mpr
      (span_convex D L U True.intro True.intro True.intro
        ((hjx'.cancel hjy').mpr hxy)
        ((hjy'.cancel hjz').mpr hyz)
        ((hLU x jx hokx hjx').mp hPx)
        ((hLU z jz hokz hjz').mp hPz))
  · intro hconv
    let A : S → Prop := fun j => ∃ x, ok x ∧ P x ∧ AddsOne H d x j
    refine ⟨A, A, fun x j hokx hj => ⟨?_, ?_⟩⟩
    · intro hPx
      exact ⟨⟨j, ⟨x, hokx, hPx, hj⟩, Reach.refl j⟩, ⟨j, Reach.refl j, ⟨x, hokx, hPx, hj⟩⟩⟩
    · rintro ⟨⟨l, ⟨xl, hokl, hPl, hjl⟩, hlj⟩, ⟨u, hju, ⟨xu, hoku, hPu, hju'⟩⟩⟩
      exact hconv ⟨hokl, l, hjl⟩ ⟨hokx, j, hj⟩ ⟨hoku, u, hju'⟩
        ((hjl.cancel hj).mp hlj) ((hj.cancel hju').mp hju) hPl hPu

/-- Immediate physical availability of any event `k` is order-convex on the entire state space. -/
theorem available_convex (H : Presentation D E) (k : E) :
    ConvexOn D (fun _ => True) (Available H k) := by
  intro x y z _ _ _ hxy hyz hx hz
  rcases hx with ⟨jx, hjx⟩
  rcases hz with ⟨jz, hjz⟩
  have hjx' : AddsOne H k x jx := hjx
  have hjz' : AddsOne H k z jz := hjz
  have hry : Ready H.net (H.seen y) k :=
    ⟨fun hyk => hjz'.2.1 ((H.reach_iff y z).mp hyz k hyk),
     fun f hfk => (H.reach_iff x y).mp hxy f (hjx'.ready.2 f hfk)⟩
  rcases (available_iff hjz'.ready).mp ⟨jz, hjz'⟩ with ⟨w, hzw, hkw⟩
  exact (available_iff hry).mpr ⟨w, hyz.trans hzw, hkw⟩

end Intrinsic.Repair
