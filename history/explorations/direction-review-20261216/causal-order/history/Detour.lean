import SquareLift
import Extension

set_option autoImplicit false

namespace Intrinsic.System

universe u v

/-!
## Detour-freeness, reduced transition systems, and discrete extensions

Projecting a transition system along a step-sending and step-lifting readout can create cycles
or non-covering shortcuts even when the source is well-behaved. Using head-step decomposition of
reachability, we characterize reducedness intrinsically as the absence of self-detours (which
pulls back directly to detour-freeness of a surjective readout) and identify rooted reduced
systems uniquely with covering-step systems of discrete `Extension`s.
-/

/-- A detour from a direct step `x → y` to an endpoint `w`: from some common origin `x`, `D` has
both a one-step transition `x → y` and a path `x → a → b →* w` of length at least two. -/
def Detour {H : Type u} (D : System H) (y w : H) : Prop :=
  ∃ x a b, D.step x y ∧ D.step x a ∧ D.step a b ∧ D.Reach b w

/-- `T` is reduced iff its reachability preorder `T.Reach` is antisymmetric and every one-step
transition `x → y` is a strict cover `T.Cover x y`. -/
def Reduced {X : Type u} (T : System X) : Prop :=
  (∀ ⦃x y⦄, T.Reach x y → T.Reach y x → x = y) ∧
  ∀ ⦃x y⦄, T.step x y → T.Cover x y

/-- Head-step decomposition of reachability: any `T.Reach x y` is either reflexive (`x = y`) or
begins with a first step `x → z` followed by `T.Reach z y`. -/
theorem Reach.cases_head {X : Type u} {T : System X} {x y : X} (h : T.Reach x y) :
    x = y ∨ ∃ z, T.step x z ∧ T.Reach z y := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hzy ih =>
    rcases ih with rfl | ⟨w, hxw, hwz⟩
    · exact Or.inr ⟨_, hzy, Reach.refl _⟩
    · exact Or.inr ⟨w, hxw, Reach.tail hwz hzy⟩

/-- A reachable path `u →* v` followed by a step `v → w` always begins with a first step `u → b`
followed by `T.Reach b w`. -/
theorem Reach.head_of_step {X : Type u} {T : System X} {u v w : X}
    (huv : T.Reach u v) (hvw : T.step v w) :
    ∃ b, T.step u b ∧ T.Reach b w := by
  rcases huv.cases_head with rfl | ⟨b, hub, hbv⟩
  · exact ⟨w, hvw, Reach.refl w⟩
  · exact ⟨b, hub, Reach.tail hbv hvw⟩

/-- Intrinsic characterization of `T.Reduced` for an arbitrary transition system `T` (without
assuming partial-order laws or finiteness): `T` is reduced iff no state `t` admits a self-detour
`T.Detour t t`. -/
theorem reduced_iff_no_self_detour {X : Type u} (T : System X) :
    T.Reduced ↔ ∀ ⦃t⦄, ¬ T.Detour t t := by
  constructor
  · rintro ⟨hanti, hcov⟩ t ⟨x, a, b, hxt, hxa, hab, hbt⟩
    rcases (hcov hxt).2.2 a (Reach.ofStep hxa) ((Reach.ofStep hab).trans hbt) with rfl | rfl
    · exact (hcov hxa).2.1 rfl
    · exact (hcov hab).2.1 (hanti (Reach.ofStep hab) hbt)
  · intro hno
    have hnoReturn : ∀ ⦃x y⦄, T.step x y → ¬ T.Reach y x := fun {_ _} hxy hyx =>
      let ⟨b, hyb, hby⟩ := hyx.head_of_step hxy
      hno ⟨_, _, b, hxy, hxy, hyb, hby⟩
    refine ⟨?_, ?_⟩
    · intro x y hxy hyx
      rcases hxy.cases_head with rfl | ⟨z, hxz, hzy⟩
      · rfl
      · exact False.elim (hnoReturn hxz (hzy.trans hyx))
    · intro x y hxy
      refine ⟨Reach.ofStep hxy, ?_, ?_⟩
      · rintro rfl
        exact hnoReturn hxy (Reach.refl x)
      · intro z hxz hzy
        rcases hxz.cases_head with rfl | ⟨a, hxa, haz⟩
        · exact Or.inl rfl
        · rcases hzy.cases_head with rfl | ⟨c, hzc, hcy⟩
          · exact Or.inr rfl
          · rcases haz.head_of_step hzc with ⟨b, hab, hbc⟩
            exact False.elim (hno ⟨x, a, b, hxy, hxa, hab, hbc.trans hcy⟩)

/-- Under `send : D.Sends T g`, any finite reachability `D.Reach x y` pushes forward to
`T.Reach (g x) (g y)` (for arbitrary `D`, `T`, `g`). -/
theorem Sends.reach {H : Type u} {X : Type v} {D : System H} {T : System X} {g : H → X}
    (send : D.Sends T g) {x y : H} (h : D.Reach x y) : T.Reach (g x) (g y) := by
  induction h with
  | refl => exact Reach.refl (g x)
  | tail _ hstep ih => exact Reach.tail ih (send hstep)

/-- Under `lift : D.Lifts T g`, any finite reachability `T.Reach (g x) v` lifts to some `y` with
`D.Reach x y` and `g y = v` (for arbitrary `D`, `T`, `g`). -/
theorem Lifts.reach {H : Type u} {X : Type v} {D : System H} {T : System X} {g : H → X}
    (lift : D.Lifts T g) {x : H} {v : X} (h : T.Reach (g x) v) :
    ∃ y, D.Reach x y ∧ g y = v := by
  generalize hu : g x = u at h
  induction h generalizing x with
  | refl => exact ⟨x, Reach.refl x, hu⟩
  | tail _ hstep ih =>
    rcases ih hu with ⟨y, hxy, hgy⟩
    rcases lift (hgy.symm ▸ hstep) with ⟨z, hyz, hgz⟩
    exact ⟨z, Reach.tail hxy hyz, hgz⟩

/-- Under `send : D.Sends T g`, any detour `D.Detour y w` pushes forward to
`T.Detour (g y) (g w)`. -/
theorem Sends.detour {H : Type u} {X : Type v} {D : System H} {T : System X} {g : H → X}
    (send : D.Sends T g) {y w : H} (h : D.Detour y w) : T.Detour (g y) (g w) :=
  let ⟨x, a, b, hxy, hxa, hab, hbw⟩ := h
  ⟨g x, g a, g b, send hxy, send hxa, send hab, send.reach hbw⟩

/-- Under surjectivity `onto` and `lift : D.Lifts T g`, any detour `T.Detour u v` lifts to a
detour `D.Detour y w` anchored at a shared preimage of its origin, with `g y = u` and `g w = v`. -/
theorem Lifts.detour {H : Type u} {X : Type v} {D : System H} {T : System X} {g : H → X}
    (lift : D.Lifts T g) (onto : ∀ v, ∃ x, g x = v) {u v : X} (h : T.Detour u v) :
    ∃ y w, D.Detour y w ∧ g y = u ∧ g w = v := by
  rcases h with ⟨s, p, q, hsu, hsp, hpq, hqv⟩
  rcases onto s with ⟨x, hgx⟩
  rcases lift (hgx.symm ▸ hsu) with ⟨y, hxy, hgy⟩
  rcases lift (hgx.symm ▸ hsp) with ⟨a, hxa, hga⟩
  rcases lift (hga.symm ▸ hpq) with ⟨b, hab, hgb⟩
  rcases lift.reach (hgb.symm ▸ hqv) with ⟨w, hbw, hgw⟩
  exact ⟨y, w, ⟨x, a, b, hxy, hxa, hab, hbw⟩, hgy, hgw⟩

/-- For arbitrary transition systems `D : System H`, `T : System X`, and any surjective map
`g : H → X` with `D.Sends T g` and `D.Lifts T g` (without assuming `D` is a partial order or
atomic), `T` is reduced iff `g` never equates the endpoints of a detour in `D`. -/
theorem reduced_iff_no_detour {H : Type u} {X : Type v}
    (D : System H) (T : System X) (g : H → X)
    (onto : ∀ v, ∃ x, g x = v) (send : D.Sends T g) (lift : D.Lifts T g) :
    T.Reduced ↔ ∀ ⦃y w⦄, D.Detour y w → g y ≠ g w := by
  rw [T.reduced_iff_no_self_detour]
  constructor
  · intro hno y w hdet hEq
    have hT := send.detour hdet
    rw [hEq] at hT
    exact hno hT
  · intro hno t hdet
    rcases lift.detour onto hdet with ⟨y, w, hdetD, hgy, hgw⟩
    exact hno hdetD (hgy.trans hgw.symm)

/-- If `T` is the covering-step system `L.steps` of a discrete `Extension X`, then `T` is reduced
(without separately assuming `T` is rooted). -/
theorem reduced_of_discrete_extension {X : Type u} {T : System X} {L : Extension X}
    (hsteps : L.steps = T) (hdisc : L.Discrete) : T.Reduced := by
  subst hsteps
  refine ⟨fun {_ _} hxy hyx => L.antisymm (L.steps_reach_le hxy) (L.steps_reach_le hyx), ?_⟩
  intro x y hxy
  exact (L.atom_iff_cover hdisc).mp hxy

/-- A discrete `Extension X` whose covering-step system `L.steps` equals `T` is uniquely determined
by `T` (without separately assuming `T` is rooted). -/
theorem extension_unique_of_steps_eq {X : Type u} {T : System X} {L₁ L₂ : Extension X}
    (h₁ : L₁.steps = T) (hd₁ : L₁.Discrete)
    (h₂ : L₂.steps = T) (hd₂ : L₂.Discrete) : L₁ = L₂ := by
  cases L₁ with | mk r₁ le₁ refl₁ trans₁ anti₁ least₁ =>
  cases L₂ with | mk r₂ le₂ refl₂ trans₂ anti₂ least₂ =>
  have hr : r₁ = r₂ := (congrArg System.root h₁).trans (congrArg System.root h₂).symm
  have hle : le₁ = le₂ := by
    funext x y
    apply propext
    have e₁ : T.Reach x y ↔ le₁ x y := h₁ ▸ hd₁ x y
    have e₂ : T.Reach x y ↔ le₂ x y := h₂ ▸ hd₂ x y
    exact e₁.symm.trans e₂
  subst hr
  subst hle
  rfl

/-- For any rooted transition system `T` (`∀ x, T.Reach T.root x`), `T.Reduced` holds iff `T` is
the covering-step system `L.steps` of a discrete `Extension X`, which is then unique. -/
theorem reduced_iff_unique_discrete_extension {X : Type u} (T : System X)
    (rooted : ∀ x, T.Reach T.root x) :
    T.Reduced ↔
      ∃ L : Extension X, L.steps = T ∧ L.Discrete ∧
        ∀ L' : Extension X, L'.steps = T → L'.Discrete → L' = L := by
  constructor
  · rintro ⟨hanti, hcov⟩
    let L : Extension X := {
      root := T.root
      le := T.Reach
      refl := Reach.refl
      trans := Reach.trans
      antisymm := fun hxy hyx => hanti hxy hyx
      least := rooted
    }
    have hAtomEq : L.Atom = T.step := by
      funext x y
      exact propext ⟨Cover.step, fun h => hcov h⟩
    have hsteps : L.steps = T := congrArg (System.mk T.root) hAtomEq
    have hdisc : L.Discrete := fun x y => by
      change L.steps.Reach x y ↔ T.Reach x y
      rw [hsteps]
    exact ⟨L, hsteps, hdisc, fun L' hsteps' hdisc' =>
      extension_unique_of_steps_eq hsteps' hdisc' hsteps hdisc⟩
  · rintro ⟨L, hsteps, hdisc, _⟩
    exact reduced_of_discrete_extension hsteps hdisc

end Intrinsic.System
