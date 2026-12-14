import FiniteTests
import Distinction
import Descent

set_option autoImplicit false

namespace Intrinsic.Inquiry

universe u v w z

variable {H : Type u} {C : Type v} {I : Type w}

/-- Operation `i` at `x` is sensitive to the postcondition's value at `y` when two
predicates agreeing everywhere except possibly at `y` yield different answers for
`F.pre i _ x`. -/
def Sensitive (F : Inquiry H C I) (i : I) (x y : H) : Prop :=
  ∃ p q : H → Prop, (∀ z, z ≠ y → (p z ↔ q z)) ∧ ¬ (F.pre i p x ↔ F.pre i q x)

/-- Intrinsic single-point dependency derived purely from `F`'s answers: `x` depends
on `y` when some operation `i` at `x` is sensitive to the target's value at `y`. -/
def Depends (F : Inquiry H C I) (x y : H) : Prop :=
  ∃ i, F.Sensitive i x y

variable (F : Inquiry H C I)

/-- `F.Depends` is the intersection of all locality relations for `F`: `F.Depends x y`
holds iff every `dep : H → H → Prop` with `F.LocalOn dep` must contain `(x, y)`. -/
theorem depends_iff (x y : H) :
    F.Depends x y ↔ ∀ dep, F.LocalOn dep → dep x y := by
  constructor
  · rintro ⟨i, p, q, hagree, hne⟩ dep hloc
    exact Classical.byContradiction fun hndep =>
      hne (hloc i x p q fun z hxz => hagree z fun hzy => hndep (hzy ▸ hxz))
  · intro hall
    exact Classical.byContradiction fun hndep => by
      let dep : H → H → Prop := fun x' y' => x' ≠ x ∨ y' ≠ y
      have hloc : F.LocalOn dep := by
        intro i x' p q hagree
        cases Classical.em (x' = x) with
        | inr hne =>
          have hpq : p = q := funext fun z => propext (hagree z (Or.inl hne))
          rw [hpq]
        | inl hx =>
          subst hx
          exact Classical.byContradiction fun hne =>
            hndep ⟨i, p, q, fun z hzy => hagree z (Or.inr hzy), hne⟩
      cases hall dep hloc with
      | inl hx => exact hx rfl
      | inr hy => exact hy rfl

/-- An inclusion-least locality relation for `F` exists if and only if `F.Depends`
itself satisfies `F.LocalOn F.Depends`. -/
theorem exists_least_localOn_iff :
    (∃ dep, F.LocalOn dep ∧ ∀ dep', F.LocalOn dep' → ∀ x y, dep x y → dep' x y) ↔
      F.LocalOn F.Depends := by
  constructor
  · rintro ⟨dep, hloc, hmin⟩ i x p q hagree
    exact hloc i x p q fun z hxz =>
      hagree z ((F.depends_iff x z).mpr fun dep' hdep' => hmin dep' hdep' x z hxz)
  · intro hloc
    exact ⟨F.Depends, hloc, fun dep' hdep' x y hxy => (F.depends_iff x y).mp hxy dep' hdep'⟩

/-- Exact obstruction to `F.LocalOn F.Depends`: intrinsic single-point dependency fails
to determine `F` iff altering a batch of individually ignorable points (`¬ F.Depends x y`)
still changes some answer `F.pre i _ x`. Thus `¬ F.Depends x y` witnesses single-point
insensitivity, not necessarily bulk irrelevance or unreachability. -/
theorem not_localOn_depends_iff :
    ¬ F.LocalOn F.Depends ↔
      ∃ i x p q, ¬ (F.pre i p x ↔ F.pre i q x) ∧
        ∀ y, ¬ (p y ↔ q y) → ¬ F.Depends x y := by
  constructor
  · intro hnloc
    exact Classical.byContradiction fun hno =>
      hnloc fun i x p q hagree =>
        Classical.byContradiction fun hne =>
          hno ⟨i, x, p, q, hne, fun y hdiff hdep => hdiff (hagree y hdep)⟩
  · rintro ⟨i, x, p, q, hne, hign⟩ hloc
    exact hne (hloc i x p q fun z hdep =>
      Classical.byContradiction fun hdiff => hign z hdiff hdep)

/-- Along any finite list `xs`, if `p` and `q` already agree on `F.Depends x`, we can
adjust `p` one non-dependent point at a time to obtain `r` matching `q` on `xs` and on
`F.Depends x`, while preserving `F.pre i _ x`. -/
private theorem replace_on_list (i : I) (x : H) (xs : List H)
    {p q : H → Prop} (hagree : ∀ z, F.Depends x z → (p z ↔ q z)) :
    ∃ r : H → Prop,
      (∀ y, y ∈ xs → (r y ↔ q y)) ∧
      (∀ z, F.Depends x z → (r z ↔ q z)) ∧
      (F.pre i r x ↔ F.pre i p x) := by
  induction xs with
  | nil =>
    exact ⟨p, (fun _ hy => nomatch hy), hagree, Iff.rfl⟩
  | cons a xs ih =>
    rcases ih with ⟨r, hxs, hdep, hpre⟩
    cases Classical.em (F.Depends x a) with
    | inl hda =>
      refine ⟨r, fun y hy => ?_, hdep, hpre⟩
      cases List.mem_cons.mp hy with
      | inl hya => exact hya ▸ hdep a hda
      | inr hyxs => exact hxs y hyxs
    | inr hnda =>
      let r' : H → Prop := fun z => (z = a ∧ q a) ∨ (z ≠ a ∧ r z)
      have ha : r' a ↔ q a :=
        ⟨fun h => h.elim (fun h1 => h1.2) (fun h2 => False.elim (h2.1 rfl)),
         fun hqa => Or.inl ⟨rfl, hqa⟩⟩
      have hne : ∀ z, z ≠ a → (r' z ↔ r z) := fun z hza =>
        ⟨fun h => h.elim (fun h1 => False.elim (hza h1.1)) (fun h2 => h2.2),
         fun hrz => Or.inr ⟨hza, hrz⟩⟩
      have hpre' : F.pre i r' x ↔ F.pre i r x :=
        Classical.byContradiction fun hdiff => hnda ⟨i, r', r, hne, hdiff⟩
      refine ⟨r', fun y hy => ?_, fun z hdz => ?_, hpre'.trans hpre⟩
      · cases Classical.em (y = a) with
        | inl hya => exact hya ▸ ha
        | inr hya =>
          cases List.mem_cons.mp hy with
          | inl h => exact False.elim (hya h)
          | inr hyxs => exact (hne y hya).trans (hxs y hyxs)
      · have hza : z ≠ a := fun h => hnda (h ▸ hdz)
        exact (hne z hza).trans (hdep z hdz)

/-- Under finite local support (`F.Supported`), `F.Depends` is a (hence the least)
locality relation for `F`. -/
theorem localOn_depends_of_supported (hsup : F.Supported) : F.LocalOn F.Depends := by
  intro i x p q hagree
  rcases hsup i x with ⟨xs, hxs⟩
  rcases F.replace_on_list i x xs hagree with ⟨r, hrq, _, hrp⟩
  exact hrp.symm.trans (hxs r q hrq)

/-- Finite local support descends along any surjection `q : H → X` to which `F` descends:
each finite support `xs` at a representative `x` maps to `xs.map q` at `q x`. -/
theorem supported_of_descends {X : Type z} {q : H → X} {G : Inquiry X C I}
    (hq : ∀ u, ∃ x, q x = u) (hd : F.Descends q G) (hsup : F.Supported) :
    G.Supported := by
  intro i u
  rcases hq u with ⟨x, rfl⟩
  rcases hsup i x with ⟨xs, hxs⟩
  refine ⟨xs.map q, fun p₁ p₂ hagree => ?_⟩
  have hpull : F.pre i (fun y => p₁ (q y)) x ↔ F.pre i (fun y => p₂ (q y)) x :=
    hxs _ _ fun y hy => hagree (q y) (List.mem_map.mpr ⟨y, hy, rfl⟩)
  exact (hd.2 i p₁ x).trans (hpull.trans (hd.2 i p₂ x).symm)

/-- Finite local support descends to `F.reduced` on effective states `F.State`,
where points are `F.Same`-classes rather than unobservable raw histories. -/
theorem supported_reduced (hsup : F.Supported) : F.reduced.Supported :=
  F.supported_of_descends F.state_onto F.reduced_exact hsup

/-- Under complete additivity of `F.pre i`, single-point sensitivity coincides with
the singleton edge relation `Edge (F.pre i)` (without assuming finiteness). -/
theorem sensitive_iff_edge (i : I) (h : Additive (F.pre i)) (x y : H) :
    F.Sensitive i x y ↔ Edge (F.pre i) x y := by
  have hm : May (Edge (F.pre i)) = F.pre i := may_edge h
  constructor
  · rintro ⟨p, q, hagree, hne⟩
    rw [← hm] at hne
    exact Classical.byContradiction fun hne_edge =>
      hne ⟨fun ⟨z, hxz, hpz⟩ => ⟨z, hxz, (hagree z fun hzy => hne_edge (hzy ▸ hxz)).mp hpz⟩,
           fun ⟨z, hxz, hqz⟩ => ⟨z, hxz, (hagree z fun hzy => hne_edge (hzy ▸ hxz)).mpr hqz⟩⟩
  · intro hedge
    refine ⟨fun z => z = y, fun _ => False,
      fun z hzy => ⟨fun h => hzy h, False.elim⟩, fun hiff => ?_⟩
    exact strict_may (Edge (F.pre i)) x (hm.symm ▸ hiff.mp hedge)

/-- When every operation `F.pre i` is completely additive, `F.LocalOn F.Depends` holds
unconditionally (even on infinite supports). -/
theorem localOn_depends_of_additive (hadd : ∀ i, Additive (F.pre i)) :
    F.LocalOn F.Depends := by
  intro i x p q hagree
  have hm : May (Edge (F.pre i)) = F.pre i := may_edge (hadd i)
  rw [← hm]
  exact ⟨fun ⟨z, hxz, hpz⟩ =>
           ⟨z, hxz, (hagree z ⟨i, (F.sensitive_iff_edge i (hadd i) x z).mpr hxz⟩).mp hpz⟩,
         fun ⟨z, hxz, hqz⟩ =>
           ⟨z, hxz, (hagree z ⟨i, (F.sensitive_iff_edge i (hadd i) x z).mpr hxz⟩).mpr hqz⟩⟩

/-- Under finite local support, any split `F.Split x y` has a first-difference witness
inside the intrinsic joint closure `JointReach F.Depends x y`, with no external
dependency graph assumed. -/
theorem exists_firstDiffAt_of_supported (hsup : F.Supported)
    {x y : H} (hxy : F.Split x y) :
    ∃ a b, JointReach F.Depends x y a ∧ JointReach F.Depends x y b ∧ F.FirstDiffAt a b :=
  F.exists_firstDiffAt_in_jointReach (F.localOn_depends_of_supported hsup) hxy

end Intrinsic.Inquiry
