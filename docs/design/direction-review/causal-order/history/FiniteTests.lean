import Distinction

set_option autoImplicit false

namespace Intrinsic.Inquiry

universe u v w

variable {H : Type u} {C : Type v} {I : Type w}

/-- Predicates expressible by genuinely finite syntax built from `True` (`top`),
atomic questions (`atom`), negation (`neg`), binary conjunction (`conj`), and
operations (`pre`). Unlike `Generated`, arbitrary intersections (`all`) are excluded,
so finite modal depth is kept strictly separate from finite syntax. -/
inductive Finitary (F : Inquiry H C I) : (H → Prop) → Prop where
  | top : Finitary F (fun _ => True)
  | atom (c : C) : Finitary F (F.ask c)
  | neg {p : H → Prop} : Finitary F p → Finitary F (fun x => ¬ p x)
  | conj {p q : H → Prop} : Finitary F p → Finitary F q → Finitary F (fun x => p x ∧ q x)
  | pre (i : I) {p : H → Prop} : Finitary F p → Finitary F (F.pre i p)

/-- Indistinguishability of histories under all `F`-finitary predicates. -/
def FinSame (F : Inquiry H C I) (x y : H) : Prop :=
  ∀ p, F.Finitary p → (p x ↔ p y)

/-- Finite local support: for every operation `i` and point `x`, there is a finite list
`xs : List H` such that `F.pre i p x` depends only on the values of `p` on `xs`.
This is a sufficient condition for `F.FinSame` to coincide with `F.Same`; the exact
characterization is `F.Stable F.FinSame` (see `finSame_eq_same_iff_stable`). -/
def Supported (F : Inquiry H C I) : Prop :=
  ∀ i x, ∃ xs : List H, ∀ p q : H → Prop,
    (∀ y, y ∈ xs → (p y ↔ q y)) → (F.pre i p x ↔ F.pre i q x)

variable (F : Inquiry H C I)

/-- The constant-false predicate is finitary (as the negation of `Finitary.top`). -/
theorem finitary_bot : F.Finitary (fun _ => False) := by
  have h : F.Finitary (fun _ => ¬ True) := Finitary.neg Finitary.top
  have heq : (fun _ : H => ¬ True) = (fun _ => False) := by
    funext _
    exact propext ⟨fun hnt => hnt trivial, False.elim⟩
  exact heq ▸ h

/-- Finitary predicates are closed under binary disjunction (via De Morgan duality). -/
theorem finitary_disj {p q : H → Prop} (hp : F.Finitary p) (hq : F.Finitary q) :
    F.Finitary (fun x => p x ∨ q x) := by
  have h : F.Finitary (fun x => ¬ (¬ p x ∧ ¬ q x)) :=
    Finitary.neg (Finitary.conj (Finitary.neg hp) (Finitary.neg hq))
  have heq : (fun x => ¬ (¬ p x ∧ ¬ q x)) = (fun x => p x ∨ q x) := by
    funext x
    apply propext
    constructor
    · intro hnn
      exact Classical.byContradiction fun hnor =>
        hnn ⟨fun hpx => hnor (Or.inl hpx), fun hqx => hnor (Or.inr hqx)⟩
    · intro hor hboth
      cases hor with
      | inl hpx => exact hboth.1 hpx
      | inr hqx => exact hboth.2 hqx
  exact heq ▸ h

/-- Every finitary predicate is `F`-generated. -/
theorem generated_of_finitary {p : H → Prop} (hp : F.Finitary p) : F.Generated p := by
  induction hp with
  | top =>
    have h : F.Generated (fun x => ∀ q : H → Prop, False → q x) :=
      Generated.all (fun _ => False) (fun _ hf => False.elim hf)
    have heq : (fun x : H => ∀ q : H → Prop, False → q x) = (fun _ => True) := by
      funext _
      exact propext ⟨fun _ => trivial, fun _ _ hf => False.elim hf⟩
    exact heq ▸ h
  | atom c => exact Generated.atom c
  | neg _ ih => exact Generated.neg ih
  | @conj p q _ _ ihp ihq =>
    let B : (H → Prop) → Prop := fun r => r = p ∨ r = q
    have h : F.Generated (fun x => ∀ r, B r → r x) :=
      Generated.all B fun r hr => by
        cases hr with
        | inl hre => exact hre ▸ ihp
        | inr hre => exact hre ▸ ihq
    have heq : (fun x => ∀ r, B r → r x) = (fun x => p x ∧ q x) := by
      funext x
      apply propext
      constructor
      · intro hall
        exact ⟨hall p (Or.inl rfl), hall q (Or.inr rfl)⟩
      · intro ⟨hpx, hqx⟩ r hr
        cases hr with
        | inl hre => exact hre ▸ hpx
        | inr hre => exact hre ▸ hqx
    exact heq ▸ h
  | pre i _ ih => exact Generated.pre i ih

/-- `F.FinSame` is an equivalence relation on `H`. -/
theorem finSame_equiv : Equivalence F.FinSame where
  refl _ _ _ := Iff.rfl
  symm h p hp := (h p hp).symm
  trans hxy hyz p hp := (hxy p hp).trans (hyz p hp)

/-- `F.Same` always refines `F.FinSame`: histories indistinguishable under all
`F`-generated predicates are indistinguishable under all finitary predicates. -/
theorem finSame_of_same {x y : H} (h : F.Same x y) : F.FinSame x y :=
  fun _ hp => h _ (F.generated_of_finitary hp)

/-- Oriented separation for finitary predicates: `x` and `y` are not `FinSame`
if and only if some finitary predicate holds at `x` and fails at `y`. -/
theorem not_finSame_iff {x y : H} :
    ¬ F.FinSame x y ↔ ∃ p, F.Finitary p ∧ p x ∧ ¬ p y := by
  constructor
  · intro h
    exact Classical.byContradiction fun hno =>
      h fun p hp =>
        ⟨fun hpx => Classical.byContradiction fun hnpy => hno ⟨p, hp, hpx, hnpy⟩,
         fun hpy => Classical.byContradiction fun hnpx =>
           hno ⟨fun z => ¬ p z, Finitary.neg hp, hnpx, fun hny => hny hpy⟩⟩
  · intro ⟨p, hp, hpx, hnpy⟩ hxy
    exact hnpy ((hxy p hp).mp hpx)

/-- Finitary adequacy criterion: `F.FinSame` coincides with `F.Same` on all pairs
if and only if `F.FinSame` is `F`-stable. -/
theorem finSame_eq_same_iff_stable :
    (∀ x y, F.FinSame x y ↔ F.Same x y) ↔ F.Stable F.FinSame := by
  constructor
  · intro heq
    have hEq : F.Same = F.FinSame := by
      funext x y
      exact propext (heq x y).symm
    exact hEq ▸ F.stable_same
  · intro hstab x y
    exact ⟨fun hxy => F.coarsest hstab hxy, fun hxy => F.finSame_of_same hxy⟩

/-- Because `F.Same` always implies `F.FinSame`, finitary adequacy fails if and only if
some `FinSame`-equivalent pair is distinguished by `F.Same`. -/
theorem not_finSame_eq_same_iff :
    ¬ (∀ x y, F.FinSame x y ↔ F.Same x y) ↔ ∃ x y, F.FinSame x y ∧ ¬ F.Same x y := by
  constructor
  · intro h
    exact Classical.byContradiction fun hno =>
      h fun x y =>
        ⟨fun hxy => Classical.byContradiction fun hns => hno ⟨x, y, hxy, hns⟩,
         fun hxy => F.finSame_of_same hxy⟩
  · intro ⟨x, y, hxy, hns⟩ heq
    exact hns ((heq x y).mp hxy)

/-- Inner induction for finite interpolation: given a `FinSame`-invariant predicate `p`
and a point `a` with `p a`, construct a single finitary predicate true at `a` and false
at every `y ∈ ys` where `¬ p y`. -/
private theorem finitary_separate_from_list {p : H → Prop} (hp : Invariant F.FinSame p)
    {a : H} (ha : p a) (ys : List H) :
    ∃ q, F.Finitary q ∧ q a ∧ ∀ y, y ∈ ys → ¬ p y → ¬ q y := by
  induction ys with
  | nil =>
    exact ⟨fun _ => True, Finitary.top, trivial, fun _ hy => nomatch hy⟩
  | cons y ys ih =>
    let ⟨q, hq, hqa, hqys⟩ := ih
    cases Classical.em (p y) with
    | inl hpy =>
      refine ⟨q, hq, hqa, fun z hz hnpz => ?_⟩
      cases List.mem_cons.mp hz with
      | inl hzy => exact False.elim (hnpz (hzy ▸ hpy))
      | inr hzys => exact hqys z hzys hnpz
    | inr hnpy =>
      have hne : ¬ F.FinSame a y := fun hay => hnpy ((hp hay).mp ha)
      let ⟨r, hr, hra, hnry⟩ := (F.not_finSame_iff).mp hne
      refine ⟨fun z => q z ∧ r z, Finitary.conj hq hr, ⟨hqa, hra⟩, fun z hz hnpz => ?_⟩
      cases List.mem_cons.mp hz with
      | inl hzy => exact fun hqr => hnry (hzy ▸ hqr.2)
      | inr hzys => exact fun hqr => hqys z hzys hnpz hqr.1

/-- Outer induction for finite interpolation: for a `FinSame`-invariant predicate `p` and
any finite lists `ts` and `ys`, construct a single finitary predicate true on all
`t ∈ ts` with `p t` and false on all `y ∈ ys` with `¬ p y`. -/
private theorem finitary_cover_avoid {p : H → Prop} (hp : Invariant F.FinSame p)
    (ts ys : List H) :
    ∃ q, F.Finitary q ∧
      (∀ t, t ∈ ts → p t → q t) ∧
      (∀ y, y ∈ ys → ¬ p y → ¬ q y) := by
  induction ts with
  | nil =>
    exact ⟨fun _ => False, F.finitary_bot, (fun _ ht _ => nomatch ht), fun _ _ _ hf => hf⟩
  | cons t ts ih =>
    let ⟨q, hq, hqts, hqys⟩ := ih
    cases Classical.em (p t) with
    | inr hnpt =>
      refine ⟨q, hq, fun u hu hpu => ?_, hqys⟩
      cases List.mem_cons.mp hu with
      | inl hut => exact False.elim (hnpt (hut ▸ hpu))
      | inr huts => exact hqts u huts hpu
    | inl hpt =>
      let ⟨r, hr, hrt, hrys⟩ := F.finitary_separate_from_list hp hpt ys
      refine ⟨fun z => q z ∨ r z, F.finitary_disj hq hr, ?_, ?_⟩
      · intro u hu hpu
        cases List.mem_cons.mp hu with
        | inl hut => exact Or.inr (hut ▸ hrt)
        | inr huts => exact Or.inl (hqts u huts hpu)
      · intro y hy hnpy hor
        cases hor with
        | inl hqy => exact hqys y hy hnpy hqy
        | inr hry => exact hrys y hy hnpy hry

/-- Finite interpolation: every `FinSame`-invariant predicate `p` agrees pointwise on any
finite list `xs : List H` with a single finitary predicate `q`. -/
theorem finitary_interpolate {p : H → Prop} (hp : Invariant F.FinSame p) (xs : List H) :
    ∃ q, F.Finitary q ∧ ∀ z, z ∈ xs → (q z ↔ p z) := by
  let ⟨q, hq, hpos, hneg⟩ := F.finitary_cover_avoid hp xs xs
  refine ⟨q, hq, fun z hz => ⟨?_, hpos z hz⟩⟩
  intro hqz
  exact Classical.byContradiction fun hnpz => hneg z hz hnpz hqz

/-- Exact obstruction to finitary adequacy: finitary tests strictly fail to determine
`F.Same` if and only if there exist `FinSame`-equivalent histories `x, y`, an operation
`i`, and a `FinSame`-invariant target `p` such that `F.pre i p` answers differently at
`x` and `y` (in either direction); moreover, this obstructing target `p` is matched
pointwise on every finite list of histories by a finitary predicate. -/
theorem finitary_obstruction_iff :
    (∃ x y, F.FinSame x y ∧ ¬ F.Same x y) ↔
      ∃ x y i p, F.FinSame x y ∧ Invariant F.FinSame p ∧
        ¬ (F.pre i p x ↔ F.pre i p y) ∧
        ∀ xs : List H, ∃ q, F.Finitary q ∧ ∀ z, z ∈ xs → (q z ↔ p z) := by
  constructor
  · intro hex
    have hnstab : ¬ F.Stable F.FinSame := fun hstab =>
      (F.not_finSame_eq_same_iff.mpr hex) (F.finSame_eq_same_iff_stable.mpr hstab)
    exact Classical.byContradiction fun hno =>
      hnstab
        ⟨fun c _ _ hxy => hxy (F.ask c) (Finitary.atom c),
         fun i p hp x y hxy =>
           Classical.byContradiction fun hne =>
             hno ⟨x, y, i, p, hxy, hp, hne, fun xs => F.finitary_interpolate hp xs⟩⟩
  · intro ⟨x, y, i, p, hxy, hp, hne, _⟩
    refine ⟨x, y, hxy, fun hsame => hne ?_⟩
    have hpSame : Invariant F.Same p := fun _ _ huv => hp (F.finSame_of_same huv)
    exact F.stable_same.2 i p hpSame hsame

/-- Finite local support implies `F.FinSame` is `F`-stable: merging the two finite
supports at `x` and `y` allows any `FinSame`-invariant target `p` to be replaced by a
single finitary interpolant. -/
theorem stable_finSame_of_supported (hsup : F.Supported) : F.Stable F.FinSame := by
  constructor
  · intro c _ _ hxy
    exact hxy (F.ask c) (Finitary.atom c)
  · intro i p hp x y hxy
    let ⟨xs, hxs⟩ := hsup i x
    let ⟨ys, hys⟩ := hsup i y
    let ⟨q, hq, hqp⟩ := F.finitary_interpolate hp (xs ++ ys)
    have hx : F.pre i p x ↔ F.pre i q x :=
      hxs p q fun z hz => (hqp z (List.mem_append_left ys hz)).symm
    have hy : F.pre i p y ↔ F.pre i q y :=
      hys p q fun z hz => (hqp z (List.mem_append_right xs hz)).symm
    have hqxy : F.pre i q x ↔ F.pre i q y := hxy (F.pre i q) (Finitary.pre i hq)
    exact hx.trans (hqxy.trans hy.symm)

/-- Under `F.Supported`, finitary tests suffice to capture `F.Same` on all pairs. -/
theorem finSame_eq_same_of_supported (hsup : F.Supported) (x y : H) :
    F.FinSame x y ↔ F.Same x y :=
  (F.finSame_eq_same_iff_stable.mpr (F.stable_finSame_of_supported hsup)) x y

private theorem const_atoms_and_pre_of_all_finSame (h : ∀ x y, F.FinSame x y) :
    (∀ c x y, F.ask c x ↔ F.ask c y) ∧
      ∀ i x y,
        (F.pre i (fun _ => True) x ↔ F.pre i (fun _ => True) y) ∧
        (F.pre i (fun _ => False) x ↔ F.pre i (fun _ => False) y) :=
  ⟨fun c x y => h x y (F.ask c) (Finitary.atom c),
   fun i x y =>
     ⟨h x y (F.pre i (fun _ => True)) (Finitary.pre i Finitary.top),
      h x y (F.pre i (fun _ => False)) (Finitary.pre i F.finitary_bot)⟩⟩

/-- Total collapse criterion for `F.FinSame`: all histories are `F.FinSame` iff every
atomic question is constant and every operation `F.pre i` is constant on `True` and
`False`. Together with `F.all_same_iff`, this states existentially that some pair is
distinguished by `F.Same` iff some pair (not necessarily the same one) is distinguished
by a finitary test. -/
theorem all_finSame_iff :
    (∀ x y, F.FinSame x y) ↔
      (∀ c x y, F.ask c x ↔ F.ask c y) ∧
        ∀ i x y,
          (F.pre i (fun _ => True) x ↔ F.pre i (fun _ => True) y) ∧
          (F.pre i (fun _ => False) x ↔ F.pre i (fun _ => False) y) :=
  ⟨F.const_atoms_and_pre_of_all_finSame,
   fun h x y => F.finSame_of_same (F.all_same_iff.mpr h x y)⟩

/-- `F.FinSame` is the universal relation if and only if `F.Same` is. -/
theorem all_finSame_iff_all_same :
    (∀ x y, F.FinSame x y) ↔ (∀ x y, F.Same x y) :=
  F.all_finSame_iff.trans F.all_same_iff.symm

end Intrinsic.Inquiry
