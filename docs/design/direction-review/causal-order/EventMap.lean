import SquareEvents

set_option autoImplicit false

namespace Intrinsic.System

universe u v

/-- A state map separates the two targets of every distinct one-step fork that admits a common
future in `D`. -/
def CornersSeparated {S : Type u} {U : Type v} (D : System S) (g : S → U) : Prop :=
  ∀ ⦃x y z : S⦄, D.step x y → D.step x z → y ≠ z → D.Bounded y z → g y ≠ g z

/-- An event map `φ` is carried by `g` when every one-step transition freshly introducing `e`
in `D` maps to a transition freshly introducing `φ e` in `T`. -/
def Carries {S : Type u} {U : Type v} (D : System S) (T : System U)
    (g : S → U) (φ : D.Event → T.Event) : Prop :=
  ∀ ⦃x y : S⦄, D.step x y → ∀ e : D.Event, D.Fresh x y e → T.Fresh (g x) (g y) (φ e)

/-- Under `CornersSeparated`, any step-preserving state map preserves `SameStep`
(without assuming `Laws`). -/
theorem sameStep_map {S : Type u} {U : Type v} {D : System S} {T : System U} {g : S → U}
    (hg : ∀ ⦃x y : S⦄, D.step x y → T.step (g x) (g y))
    (hsep : D.CornersSeparated g)
    {x y z w : S} (hs : D.SameStep x y z w) :
    T.SameStep (g x) (g y) (g z) (g w) := by
  induction hs with
  | refl hxy => exact SameStep.refl (hg hxy)
  | opposite hxy hxz hne hyu hzu =>
    exact SameStep.opposite (hg hxy) (hg hxz)
      (hsep hxy hxz hne ⟨_, Reach.ofStep hyu, Reach.ofStep hzu⟩) (hg hyu) (hg hzu)
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Under `D.Laws` and `T.Laws`, a step-preserving state map carries at most one event map. -/
theorem carries_unique {S : Type u} {U : Type v} {D : System S} {T : System U} {g : S → U}
    (h : D.Laws) (k : T.Laws)
    (hg : ∀ ⦃x y : S⦄, D.step x y → T.step (g x) (g y))
    {φ ψ : D.Event → T.Event}
    (hφ : D.Carries T g φ) (hψ : D.Carries T g ψ) : φ = ψ := by
  funext e
  rcases h.event_exists_step e with ⟨x, y, hxy, he⟩
  exact k.fresh_unique (hg hxy) (hφ hxy e he) (hψ hxy e he)

/-- Carrying any event map forces `g` to separate every bounded one-step fork in `D`. -/
theorem cornersSeparated_of_carries {S : Type u} {U : Type v} {D : System S} {T : System U}
    {g : S → U} {φ : D.Event → T.Event}
    (h : D.Laws) (hφ : D.Carries T g φ) : D.CornersSeparated g := by
  intro x y z hxy hxz hne hb hgy
  rcases (h.square_iff hxy hxz hne).mp hb with ⟨u, hyu, hzu⟩
  rcases h.step_exists_fresh hxy with ⟨e, hxye⟩
  have hzue : D.Fresh z u e := h.fresh_of_opposite hxy hxz hne hyu hxye
  have hgye : T.Present (g y) (φ e) := (hφ hxy e hxye).2
  exact (hφ hzu e hzue).1 (hgy ▸ hgye)

/-- A step-preserving map between lawful systems separates bounded one-step forks iff it carries
a unique event map `D.Event → T.Event` (without assuming root preservation or step reflection). -/
theorem cornersSeparated_iff_exists_unique_carries
    {S : Type u} {U : Type v} {D : System S} {T : System U} {g : S → U}
    (h : D.Laws) (k : T.Laws)
    (hg : ∀ ⦃x y : S⦄, D.step x y → T.step (g x) (g y)) :
    D.CornersSeparated g ↔
      ∃ φ : D.Event → T.Event,
        D.Carries T g φ ∧ ∀ ψ : D.Event → T.Event, D.Carries T g ψ → ψ = φ := by
  constructor
  · intro hsep
    have hex : ∀ e : D.Event, ∃ f : T.Event,
        ∀ ⦃x y : S⦄, D.step x y → D.Fresh x y e → T.Fresh (g x) (g y) f := by
      intro e
      rcases h.event_exists_step e with ⟨x₀, y₀, hx₀y₀, hfresh₀⟩
      rcases k.step_exists_fresh (hg hx₀y₀) with ⟨f, hf⟩
      refine ⟨f, fun {x y} hxy hfresh => ?_⟩
      have hsame : T.SameStep (g x₀) (g y₀) (g x) (g y) :=
        sameStep_map hg hsep (h.sameStep_of_fresh hx₀y₀ hxy hfresh₀ hfresh)
      exact (k.fresh_iff_of_sameStep hsame f).mp hf
    let φ : D.Event → T.Event := fun e => Classical.choose (hex e)
    have hφ : D.Carries T g φ := fun {_ _} hxy e he => Classical.choose_spec (hex e) hxy he
    exact ⟨φ, hφ, fun ψ hψ => carries_unique h k hg hψ hφ⟩
  · rintro ⟨_, hφ, _⟩
    exact cornersSeparated_of_carries h hφ

private theorem not_present_root {S : Type u} {D : System S} (h : D.Laws) (e : D.Event) :
    ¬ D.Present D.root e :=
  fun he => e.property.1 (h.antisymm he (h.rooted e.val))

/-- Along a root- and step-preserving map, a carried event map sends the present events of every
state `x` onto the present events of `g x`. -/
theorem present_map_iff {S : Type u} {U : Type v} {D : System S} {T : System U}
    {g : S → U} {φ : D.Event → T.Event}
    (h : D.Laws) (k : T.Laws)
    (hg : ∀ ⦃x y : S⦄, D.step x y → T.step (g x) (g y))
    (hroot : g D.root = T.root) (hφ : D.Carries T g φ)
    (x : S) (f : T.Event) :
    T.Present (g x) f ↔ ∃ e : D.Event, D.Present x e ∧ φ e = f := by
  induction h.rooted x with
  | refl =>
    constructor
    · intro hf
      exact False.elim (not_present_root k f (hroot ▸ hf))
    · rintro ⟨e, he, _⟩
      exact False.elim (not_present_root h e he)
  | @tail a b _ hab ih =>
    rcases h.step_exists_fresh hab with ⟨e₀, he₀⟩
    have hφ₀ : T.Fresh (g a) (g b) (φ e₀) := hφ hab e₀ he₀
    rw [k.present_target_iff_of_fresh (hg hab) hφ₀ f]
    constructor
    · rintro (hga | rfl)
      · rcases ih.mp hga with ⟨e, hae, hEq⟩
        exact ⟨e, hae.trans (Reach.ofStep hab), hEq⟩
      · exact ⟨e₀, he₀.2, rfl⟩
    · rintro ⟨e, hbe, rfl⟩
      rcases (h.present_target_iff_of_fresh hab he₀ e).mp hbe with hae | rfl
      · exact Or.inl (ih.mpr ⟨e, hae, rfl⟩)
      · exact Or.inr rfl

/-- Matching state-wise present event sets forces `g` to preserve the root state. -/
theorem root_eq_of_present_map {S : Type u} {U : Type v} {D : System S} {T : System U}
    {g : S → U} {φ : D.Event → T.Event}
    (h : D.Laws) (k : T.Laws)
    (hpres : ∀ (x : S) (f : T.Event), T.Present (g x) f ↔ ∃ e : D.Event, D.Present x e ∧ φ e = f) :
    g D.root = T.root := by
  refine k.antisymm ?_ (k.rooted (g D.root))
  refine (k.reach_iff_present (g D.root) T.root).mpr fun f hf => ?_
  rcases (hpres D.root f).mp hf with ⟨e, he, _⟩
  exact False.elim (not_present_root h e he)

/-- Along a step-preserving map, matching state-wise present event sets recovers `Carries`. -/
theorem carries_of_present_map {S : Type u} {U : Type v} {D : System S} {T : System U}
    {g : S → U} {φ : D.Event → T.Event}
    (h : D.Laws) (k : T.Laws)
    (hg : ∀ ⦃x y : S⦄, D.step x y → T.step (g x) (g y))
    (hpres : ∀ (x : S) (f : T.Event), T.Present (g x) f ↔ ∃ e : D.Event, D.Present x e ∧ φ e = f) :
    D.Carries T g φ := by
  intro x y hxy e he
  rcases k.step_exists_fresh (hg hxy) with ⟨f, hfnx, hfy⟩
  rcases (hpres y f).mp hfy with ⟨e', hye', hEq⟩
  have hnxe' : ¬ D.Present x e' := fun hxe' => hfnx ((hpres x f).mpr ⟨e', hxe', hEq⟩)
  have heEq : e = e' := h.fresh_unique hxy he ⟨hnxe', hye'⟩
  rw [heEq, hEq]
  exact ⟨hfnx, hfy⟩

/-- Under `D.Laws`, `T.Laws`, and step preservation, preserving the root and carrying `φ`
is equivalent to `φ` mapping every state's present event set onto that of its image. -/
theorem root_and_carries_iff_present_map {S : Type u} {U : Type v} {D : System S} {T : System U}
    {g : S → U} {φ : D.Event → T.Event}
    (h : D.Laws) (k : T.Laws)
    (hg : ∀ ⦃x y : S⦄, D.step x y → T.step (g x) (g y)) :
    (g D.root = T.root ∧ D.Carries T g φ) ↔
      ∀ (x : S) (f : T.Event), T.Present (g x) f ↔ ∃ e : D.Event, D.Present x e ∧ φ e = f :=
  ⟨fun ⟨hroot, hφ⟩ => present_map_iff h k hg hroot hφ,
   fun hpres => ⟨root_eq_of_present_map h k hpres, carries_of_present_map h k hg hpres⟩⟩

/-- A step-preserving map between lawful systems preserves the root and separates bounded
one-step forks iff there is a unique event map matching state-wise present event sets. -/
theorem root_and_cornersSeparated_iff_exists_unique_present_map
    {S : Type u} {U : Type v} {D : System S} {T : System U} {g : S → U}
    (h : D.Laws) (k : T.Laws)
    (hg : ∀ ⦃x y : S⦄, D.step x y → T.step (g x) (g y)) :
    (g D.root = T.root ∧ D.CornersSeparated g) ↔
      ∃ φ : D.Event → T.Event,
        (∀ (x : S) (f : T.Event), T.Present (g x) f ↔ ∃ e : D.Event, D.Present x e ∧ φ e = f) ∧
        ∀ ψ : D.Event → T.Event,
          (∀ (x : S) (f : T.Event), T.Present (g x) f ↔ ∃ e : D.Event, D.Present x e ∧ ψ e = f) →
            ψ = φ := by
  constructor
  · rintro ⟨hroot, hsep⟩
    rcases (cornersSeparated_iff_exists_unique_carries h k hg).mp hsep with ⟨φ, hφ, huniq⟩
    exact ⟨φ, present_map_iff h k hg hroot hφ,
      fun ψ hψ => huniq ψ (carries_of_present_map h k hg hψ)⟩
  · rintro ⟨φ, hpres, _⟩
    exact ⟨root_eq_of_present_map h k hpres,
      cornersSeparated_of_carries h (carries_of_present_map h k hg hpres)⟩

end Intrinsic.System
