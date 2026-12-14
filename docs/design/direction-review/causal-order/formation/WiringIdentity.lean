import Wiring

/-!
# WiringIdentity: Exact Recovery of Rooted Well-Founded Diagrams up to Isomorphism

Under general formation laws (quantifying over all carriers `V : Type u` and all
local laws `R : Law P V`, without restricting to laws supported on a fixed tree
predicate `L`), feasibility judgments alone recover any rooted, well-founded
sharing diagram up to unique isomorphism:

- Every wiring morphism preserves immediate prerequisites (`map_earlier`) and
  their transitive closure (`map_transGen_earlier`), so well-foundedness of
  `Earlier` pulls back along any wiring morphism (`wellFounded_of_mapsTo`).
- On a well-founded diagram, no wiring endomorphism can map any node strictly
  earlier than itself (`not_transGen_earlier_endo`). When the diagram is also
  rooted, every node is either the root or strictly earlier than it
  (`eq_root_or_transGen_earlier`), forcing every endomorphism to fix `root`
  (`endo_root`) and hence to be the identity (`endo_eq_id`).
- Consequently, for any rooted, well-founded diagram `D` and any rooted diagram
  `E` (without assuming `WellFounded E.Earlier`, finiteness, or shared
  unfoldings), mutual wiring morphisms `D.MapsTo E ∧ E.MapsTo D` are necessary
  and sufficient for `D.Isomorphic E` (`isomorphic_iff_mapsTo`) — pulling
  well-foundedness of `E.Earlier` back along the reverse morphism — and any such
  isomorphism is unique in both directions (`isomorphic_unique`).
- Combining with `Wiring.mapsTo_iff` yields `isomorphic_iff_feasible_equiv`:
  a rooted, well-founded diagram `D` and a rooted diagram `E` are isomorphic if
  and only if they have the exact same feasible laws across all `V : Type u` and
  `R : Law P V`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation.Diagram

universe u

private theorem sigma_snd_eq {α : Type u} {β : α → Type u} {a : α} {x y : β a}
    (h : (⟨a, x⟩ : Sigma β) = ⟨a, y⟩) : x = y :=
  eq_of_heq ((congrArg (fun z : Sigma β => HEq x z.2) h).mp (HEq.refl x))

private theorem transGen_trans {α : Type u} {r : α → α → Prop} {x y z : α}
    (hxy : Relation.TransGen r x y) (hyz : Relation.TransGen r y z) :
    Relation.TransGen r x z := by
  induction hyz with
  | single h => exact Relation.TransGen.tail hxy h
  | tail _ h ih => exact Relation.TransGen.tail ih h

variable {S : Type u} {P : S → Type u} {N M : Type u}
variable (D : Diagram P N)

/-- Two diagrams `D` and `E` are isomorphic when there are mutually inverse,
root-preserving wiring morphisms between them. -/
def Isomorphic (E : Diagram P M) : Prop :=
  ∃ (f : N → M) (g : M → N),
    D.Runs E.incidence f ∧
    E.Runs D.incidence g ∧
    f D.root = E.root ∧
    g E.root = D.root ∧
    (∀ x, g (f x) = x) ∧
    (∀ y, f (g y) = y)

/-- A wiring morphism preserves immediate prerequisites `Earlier`. -/
theorem map_earlier {E : Diagram P M} {f : N → M} (hf : D.Runs E.incidence f)
    {m n : N} (h : D.Earlier m n) : E.Earlier (f m) (f n) := by
  rcases h with ⟨i, rfl⟩
  have hfn :
      (⟨D.op n, fun k => f (D.src n k)⟩ : Σ b, P b → M) = ⟨E.op (f n), E.src (f n)⟩ :=
    hf n
  exact (congrArg (fun z : Σ b, P b → M => ∃ j, z.2 j = f (D.src n i)) hfn).mp ⟨i, rfl⟩

/-- Well-foundedness of `Earlier` pulls back along any wiring morphism: if
`D.MapsTo E` and `E.Earlier` is well-founded, then `D.Earlier` is well-founded. -/
theorem wellFounded_of_mapsTo {E : Diagram P M}
    (h : D.MapsTo E) (hwE : WellFounded E.Earlier) :
    WellFounded D.Earlier := by
  rcases h with ⟨f, hf⟩
  have hsub : Subrelation D.Earlier (InvImage E.Earlier f) := by
    intro m n hmn
    exact D.map_earlier hf hmn
  exact Subrelation.wf hsub (InvImage.wf f hwE)

/-- A wiring morphism preserves the transitive prerequisite order
`Relation.TransGen Earlier`. -/
theorem map_transGen_earlier {E : Diagram P M} {f : N → M} (hf : D.Runs E.incidence f)
    {x y : N} (h : Relation.TransGen D.Earlier x y) :
    Relation.TransGen E.Earlier (f x) (f y) := by
  induction h with
  | single hxy => exact Relation.TransGen.single (D.map_earlier hf hxy)
  | tail _ hbc ih => exact Relation.TransGen.tail ih (D.map_earlier hf hbc)

/-- Every node reachable from `D.root` is either `D.root` itself or strictly
earlier than `D.root` in the transitive prerequisite order. -/
theorem eq_root_or_transGen_earlier_of_at {n : N} {p : Addr P} (h : D.At n p) :
    n = D.root ∨ Relation.TransGen D.Earlier n D.root := by
  induction h with
  | root => exact Or.inl rfl
  | @down m _ _ i ih =>
    right
    have hstep : D.Earlier (D.src m i) m := ⟨i, rfl⟩
    cases ih with
    | inl hm =>
      exact Relation.TransGen.single ((congrArg (D.Earlier (D.src m i)) hm).mp hstep)
    | inr hmr =>
      exact transGen_trans (Relation.TransGen.single hstep) hmr

/-- In a rooted diagram, every node is either `D.root` or strictly earlier than
`D.root`. -/
theorem eq_root_or_transGen_earlier (hD : D.Rooted) (n : N) :
    n = D.root ∨ Relation.TransGen D.Earlier n D.root :=
  let ⟨_, hp⟩ := hD n
  D.eq_root_or_transGen_earlier_of_at hp

/-- Under well-founded prerequisite dependencies, no wiring endomorphism of `D`
can move any node strictly earlier than itself. -/
theorem not_transGen_earlier_endo (hwD : WellFounded D.Earlier)
    {h : N → N} (hh : D.Runs D.incidence h) (x : N) :
    ¬ Relation.TransGen D.Earlier (h x) x := by
  refine hwD.transGen.induction (C := fun y => ¬ Relation.TransGen D.Earlier (h y) y) x ?_
  intro y ih hy
  exact ih (h y) hy (D.map_transGen_earlier hh hy)

/-- Any wiring endomorphism of a rooted, well-founded diagram fixes `D.root`. -/
theorem endo_root (hD : D.Rooted) (hwD : WellFounded D.Earlier)
    {h : N → N} (hh : D.Runs D.incidence h) :
    h D.root = D.root := by
  cases D.eq_root_or_transGen_earlier hD (h D.root) with
  | inl hEq => exact hEq
  | inr hLt => exact False.elim (D.not_transGen_earlier_endo hwD hh D.root hLt)

/-- Two wiring morphisms out of `D` that agree at `D.root` agree on every
reachable node. -/
theorem runs_eq_of_root_eq_at {E : Diagram P M} {f g : N → M}
    (hf : D.Runs E.incidence f) (hg : D.Runs E.incidence g)
    (hroot : f D.root = g D.root) {n : N} {p : Addr P} (hat : D.At n p) :
    f n = g n := by
  induction hat with
  | root => exact hroot
  | @down m _ _ i ih =>
    have hfm :
        (⟨D.op m, fun k => f (D.src m k)⟩ : Σ b, P b → M) = ⟨E.op (f m), E.src (f m)⟩ :=
      hf m
    have hgm :
        (⟨D.op m, fun k => g (D.src m k)⟩ : Σ b, P b → M) = ⟨E.op (g m), E.src (g m)⟩ :=
      hg m
    have hfg :
        (⟨E.op (f m), E.src (f m)⟩ : Σ b, P b → M) = ⟨E.op (g m), E.src (g m)⟩ :=
      congrArg (fun k => (⟨E.op k, E.src k⟩ : Σ b, P b → M)) ih
    have hkids : (fun k => f (D.src m k)) = (fun k => g (D.src m k)) :=
      sigma_snd_eq (hfm.trans (hfg.trans hgm.symm))
    exact congrFun hkids i

/-- Two wiring morphisms out of a rooted diagram that agree at `D.root` agree
everywhere. -/
theorem runs_eq_of_root_eq {E : Diagram P M} (hD : D.Rooted) {f g : N → M}
    (hf : D.Runs E.incidence f) (hg : D.Runs E.incidence g)
    (hroot : f D.root = g D.root) (x : N) :
    f x = g x :=
  let ⟨_, hp⟩ := hD x
  D.runs_eq_of_root_eq_at hf hg hroot hp

/-- Rigidity of rooted, well-founded diagrams: every wiring endomorphism of `D`
is the identity. -/
theorem endo_eq_id (hD : D.Rooted) (hwD : WellFounded D.Earlier)
    {h : N → N} (hh : D.Runs D.incidence h) (x : N) :
    h x = x :=
  have hid : D.Runs D.incidence (fun m => m) := fun _ => rfl
  D.runs_eq_of_root_eq hD hh hid (D.endo_root hD hwD hh) x

/-- When `D` and `E` are rooted, `D.Earlier` is well-founded, and wiring
morphisms exist in both directions, the forward morphism preserves the root. -/
theorem mapsTo_root_eq {E : Diagram P M}
    (hD : D.Rooted) (hwD : WellFounded D.Earlier) (hE : E.Rooted)
    {f : N → M} {g : M → N}
    (hf : D.Runs E.incidence f) (hg : E.Runs D.incidence g) :
    f D.root = E.root := by
  cases E.eq_root_or_transGen_earlier hE (f D.root) with
  | inl hEq => exact hEq
  | inr hLt =>
    have hgf : D.Runs D.incidence (fun x => g (f x)) := D.run_pullback hf hg
    have h1 : Relation.TransGen D.Earlier (g (f D.root)) (g E.root) :=
      E.map_transGen_earlier hg hLt
    have h2 : Relation.TransGen D.Earlier (g (f D.root)) D.root := by
      cases D.eq_root_or_transGen_earlier hD (g E.root) with
      | inl hgroot =>
        exact (congrArg (Relation.TransGen D.Earlier (g (f D.root))) hgroot).mp h1
      | inr hgLt =>
        exact transGen_trans h1 hgLt
    exact False.elim (D.not_transGen_earlier_endo hwD hgf D.root h2)

/-- Bidirectional `MapsTo` characterizes isomorphism between a rooted,
well-founded diagram `D` and any rooted diagram `E` (arbitrary node sets,
arbitrary port types, arbitrary sharing; `WellFounded E.Earlier` is inferred
from `E.MapsTo D` and `hwD`). -/
theorem isomorphic_iff_mapsTo (E : Diagram P M)
    (hD : D.Rooted) (hwD : WellFounded D.Earlier) (hE : E.Rooted) :
    D.Isomorphic E ↔ D.MapsTo E ∧ E.MapsTo D := by
  constructor
  · rintro ⟨f, g, hf, hg, _, _, _, _⟩
    exact ⟨⟨f, hf⟩, ⟨g, hg⟩⟩
  · rintro ⟨⟨f, hf⟩, ⟨g, hg⟩⟩
    have hwE : WellFounded E.Earlier := E.wellFounded_of_mapsTo ⟨g, hg⟩ hwD
    exact ⟨f, g, hf, hg,
      D.mapsTo_root_eq hD hwD hE hf hg,
      E.mapsTo_root_eq hE hwE hD hg hf,
      D.endo_eq_id hD hwD (D.run_pullback hf hg),
      E.endo_eq_id hE hwE (E.run_pullback hg hf)⟩

/-- Exact recovery from feasibility judgments across all carriers `V : Type u`
and all local formation laws `R : Law P V` (unrestricted, not fixed to a single
tree support `L`): a rooted, well-founded diagram `D` and a rooted diagram `E`
(without presupposing `WellFounded E.Earlier`) are isomorphic if and only if
they have the exact same feasible laws. -/
theorem isomorphic_iff_feasible_equiv (E : Diagram P M)
    (hD : D.Rooted) (hwD : WellFounded D.Earlier) (hE : E.Rooted) :
    D.Isomorphic E ↔
      ∀ (V : Type u) (R : Law P V), D.Feasible R ↔ E.Feasible R := by
  rw [D.isomorphic_iff_mapsTo E hD hwD hE, D.mapsTo_iff E, E.mapsTo_iff D]
  constructor
  · rintro ⟨hDE, hED⟩ V R
    exact ⟨hED V R, hDE V R⟩
  · intro h
    exact ⟨fun V R hE' => (h V R).mpr hE', fun V R hD' => (h V R).mp hD'⟩

/-- If `D` and `E` are rooted, `D.Earlier` is well-founded, and some reverse
wiring morphism `E.MapsTo D` exists, then any two wiring morphisms from `D` to
`E` coincide pointwise. -/
theorem runs_unique_of_reverse {E : Diagram P M}
    (hD : D.Rooted) (hwD : WellFounded D.Earlier) (hE : E.Rooted)
    {f₁ f₂ : N → M} (hf₁ : D.Runs E.incidence f₁) (hf₂ : D.Runs E.incidence f₂)
    (hrev : E.MapsTo D) (x : N) :
    f₁ x = f₂ x := by
  rcases hrev with ⟨g, hg⟩
  have hr₁ : f₁ D.root = E.root := D.mapsTo_root_eq hD hwD hE hf₁ hg
  have hr₂ : f₂ D.root = E.root := D.mapsTo_root_eq hD hwD hE hf₂ hg
  exact D.runs_eq_of_root_eq hD hf₁ hf₂ (hr₁.trans hr₂.symm) x

/-- Uniqueness of isomorphism between a rooted, well-founded diagram `D` and a
rooted diagram `E` (`WellFounded E.Earlier` follows from `hg₁` and `hwD`): any
two pairs of mutual wiring morphisms between `D` and `E` coincide pointwise in
both directions. -/
theorem isomorphic_unique {E : Diagram P M}
    (hD : D.Rooted) (hwD : WellFounded D.Earlier) (hE : E.Rooted)
    {f₁ f₂ : N → M} {g₁ g₂ : M → N}
    (hf₁ : D.Runs E.incidence f₁) (hg₁ : E.Runs D.incidence g₁)
    (hf₂ : D.Runs E.incidence f₂) (hg₂ : E.Runs D.incidence g₂) :
    (∀ x, f₁ x = f₂ x) ∧ (∀ y, g₁ y = g₂ y) :=
  let hwE : WellFounded E.Earlier := E.wellFounded_of_mapsTo ⟨g₁, hg₁⟩ hwD
  ⟨fun x => D.runs_unique_of_reverse hD hwD hE hf₁ hf₂ ⟨g₁, hg₁⟩ x,
   fun y => E.runs_unique_of_reverse hE hwE hD hg₁ hg₂ ⟨f₁, hf₁⟩ y⟩

end Intrinsic.Formation.Diagram
