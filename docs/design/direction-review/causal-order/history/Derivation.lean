import Inquiry

set_option autoImplicit false

namespace Intrinsic.Inquiry

universe u v w

variable {H : Type u} {C : Type v} {I : Type w}

/-- Least (well-founded) derivation closure of a target predicate `p` under the
`J`-permitted local rules of `F`. No time axis, transition graph, step path,
finite depth, finite branching, or monotonicity of `F.pre` is assumed.
In `use`, an `F`-generated subgoal `q` is required whose every element derives
`p`; when `F.pre i` is non-monotone, `q` cannot in general be replaced by a
superset such as `F.Derives J p`. -/
inductive Derives (F : Inquiry H C I) (J : I → Prop) (p : H → Prop) : H → Prop where
  | done {x : H} (hx : p x) : Derives F J p x
  | use {i : I} {q : H → Prop} {x : H} (hi : J i) (hq : F.Generated q) (hx : F.pre i q x)
      (sub : ∀ y, q y → Derives F J p y) : Derives F J p x

/-- An `F`-generated predicate `K` closed under every `J`-permitted local rule
`F.pre i` whenever an `F`-generated subgoal `q` implies `K` pointwise. -/
def Cut (F : Inquiry H C I) (J : I → Prop) (K : H → Prop) : Prop :=
  F.Generated K ∧ ∀ i, J i → ∀ q, F.Generated q → (∀ y, q y → K y) → ∀ x, F.pre i q x → K x

/-- Adjoining the derivation closure operator `F.Derives J` as an additional
operation (`none`) to `F`, keeping all atomic questions and existing operations
(`some i`). -/
def withClosure (F : Inquiry H C I) (J : I → Prop) : Inquiry H C (Option I) :=
  ⟨F.ask, fun a => match a with | some i => F.pre i | none => F.Derives J⟩

/-- Every `J`-permitted rule application `F.pre i p x` on an `F`-generated
subgoal `p` can be witnessed by deriving a single `F.Same`-equivalence class
contained in `p`. -/
def SingleTarget (F : Inquiry H C I) (J : I → Prop) : Prop :=
  ∀ i, J i → ∀ p, F.Generated p → ∀ x, F.pre i p x → ∃ y, p y ∧ F.Derives J (F.Same y) x

variable (F : Inquiry H C I) (J : I → Prop)

/-- Monadic bind (leaf substitution) for `F.Derives J`: for arbitrary predicates
`p, q : H → Prop` and `x : H`, if `x` derives `p` and every `y` satisfying `p y`
derives `q`, then `x` derives `q`. Proven by structural induction on the
well-founded derivation tree. -/
theorem derives_bind {p q : H → Prop} {x : H}
    (h : F.Derives J p x) (sub : ∀ y, p y → F.Derives J q y) :
    F.Derives J q x := by
  induction h with
  | done hx => exact sub _ hx
  | use hi hq hx _ ih => exact Derives.use hi hq hx ih

/-- For any `F`-generated target `p`, the derived predicate `F.Derives J p` is
again `F`-generated. Proven without recursion by showing `F.Same`-invariance at
the root of a derivation. -/
theorem generated_derives {p : H → Prop} (hp : F.Generated p) :
    F.Generated (F.Derives J p) := by
  refine (F.generated_iff (F.Derives J p)).mpr ?_
  have step : ∀ {x y : H}, F.Same x y → F.Derives J p x → F.Derives J p y := by
    intro x y hxy hx
    cases hx with
    | done hpx =>
      exact Derives.done ((hxy p hp).mp hpx)
    | use hi hq hpre hsub =>
      exact Derives.use hi hq ((hxy _ (Generated.pre _ hq)).mp hpre) hsub
  intro x y hxy
  exact ⟨step hxy, step (F.same_equiv.symm hxy)⟩

/-- Cut characterization of `F.Derives J p`: for any `F`-generated `p` and any
`x : H`, `F.Derives J p x` holds iff every `J`-cut `K` containing `p` holds at
`x`. -/
theorem derives_iff_cuts {p : H → Prop} (hp : F.Generated p) (x : H) :
    F.Derives J p x ↔ ∀ K, F.Cut J K → (∀ y, p y → K y) → K x := by
  constructor
  · intro h K hK hpK
    induction h with
    | done hy => exact hpK _ hy
    | use hi hq hpre _ ih => exact hK.2 _ hi _ hq ih _ hpre
  · intro hall
    have hcut : F.Cut J (F.Derives J p) :=
      ⟨F.generated_derives J hp,
        fun _ hi _ hq hsub _ hpre => Derives.use hi hq hpre hsub⟩
    exact hall (F.Derives J p) hcut (fun _ hy => Derives.done hy)

/-- Pointwise cut characterization for `F.Same`-classes: for all `x, y : H`,
`x` derives the equivalence class `F.Same y` iff every `J`-cut `K` holding at
`y` also holds at `x`. -/
theorem derives_class_iff (x y : H) :
    F.Derives J (F.Same y) x ↔ ∀ K, F.Cut J K → K y → K x := by
  rw [F.derives_iff_cuts J (F.generated_class y) x]
  constructor
  · intro h K hK hKy
    exact h K hK (fun z hyz => (hyz K hK.1).mp hKy)
  · intro h K hK hsub
    exact h K hK (hsub y (F.same_equiv.refl y))

/-- Adjoining `F.Derives J` as a new operation produces no new generated
predicates: for every `p : H → Prop`, `(F.withClosure J).Generated p` iff
`F.Generated p`. -/
theorem generated_withClosure (p : H → Prop) :
    (F.withClosure J).Generated p ↔ F.Generated p := by
  constructor
  · intro hp
    exact (F.withClosure J).generated_mono (G := F)
      (fun c => Generated.atom c)
      (fun a q hq => match a with
        | some i => Generated.pre i hq
        | none => F.generated_derives J hq)
      hp
  · intro hp
    exact F.generated_mono (G := F.withClosure J)
      (fun c => Generated.atom c)
      (fun i q hq => Generated.pre (some i) hq)
      hp

/-- Adjoining `F.Derives J` preserves indistinguishability: for all `x, y : H`,
`(F.withClosure J).Same x y` iff `F.Same x y`. -/
theorem same_withClosure (x y : H) :
    (F.withClosure J).Same x y ↔ F.Same x y := by
  constructor
  · intro h p hp
    exact h p ((F.generated_withClosure J p).mpr hp)
  · intro h p hp
    exact h p ((F.generated_withClosure J p).mp hp)

/-- Under `F.SingleTarget J`, for any `F`-generated target `p` and any `x : H`,
deriving `p` from `x` is equivalent to deriving some single `F.Same`-class
`F.Same y` with `p y`. -/
theorem derives_iff_single (hs : F.SingleTarget J) {p : H → Prop} (hp : F.Generated p) (x : H) :
    F.Derives J p x ↔ ∃ y, p y ∧ F.Derives J (F.Same y) x := by
  constructor
  · intro h
    induction h with
    | done hx =>
      exact ⟨_, hx, Derives.done (F.same_equiv.refl _)⟩
    | use hi hq hpre _ ih =>
      let ⟨y, hqy, hxy⟩ := hs _ hi _ hq _ hpre
      let ⟨z, hpz, hyz⟩ := ih y hqy
      refine ⟨z, hpz, F.derives_bind J hxy ?_⟩
      intro u hyu
      exact (hyu (F.Derives J (F.Same z))
        (F.generated_derives J (F.generated_class z))).mp hyz
  · intro ⟨y, hpy, hxy⟩
    exact F.derives_bind J hxy (fun z hyz => Derives.done ((hyz p hp).mp hpy))

/-- `F.SingleTarget J` holds iff `F.Derives J` commutes with arbitrary unions
of families `B` of `F`-generated predicates, for every `x : H`. -/
theorem singleTarget_iff :
    F.SingleTarget J ↔
      ∀ (B : (H → Prop) → Prop), (∀ p, B p → F.Generated p) →
        ∀ x, F.Derives J (fun z => ∃ p, B p ∧ p z) x ↔ ∃ p, B p ∧ F.Derives J p x := by
  constructor
  · intro hs B hB x
    have hU : F.Generated (fun z => ∃ p, B p ∧ p z) := by
      refine (F.generated_iff (fun z => ∃ p, B p ∧ p z)).mpr ?_
      intro u v huv
      constructor
      · intro ⟨p, hpB, hpu⟩
        exact ⟨p, hpB, (huv p (hB p hpB)).mp hpu⟩
      · intro ⟨p, hpB, hpv⟩
        exact ⟨p, hpB, (huv p (hB p hpB)).mpr hpv⟩
    constructor
    · intro hx
      let ⟨y, ⟨p, hpB, hpy⟩, hxy⟩ := (F.derives_iff_single J hs hU x).mp hx
      exact ⟨p, hpB, (F.derives_iff_single J hs (hB p hpB) x).mpr ⟨y, hpy, hxy⟩⟩
    · intro ⟨p, hpB, hx⟩
      exact F.derives_bind J hx (fun y hpy => Derives.done ⟨p, hpB, hpy⟩)
  · intro h i hi p hp x hpre
    let B : (H → Prop) → Prop := fun q => ∃ y, p y ∧ q = F.Same y
    have hB : ∀ q, B q → F.Generated q := by
      intro q ⟨y, _, hqe⟩
      exact hqe.symm ▸ F.generated_class y
    have hU : F.Derives J (fun z => ∃ q, B q ∧ q z) x :=
      Derives.use hi hp hpre (fun y hpy =>
        Derives.done ⟨F.Same y, ⟨y, hpy, rfl⟩, F.same_equiv.refl y⟩)
    let ⟨q, ⟨y, hpy, hqe⟩, hqx⟩ := (h B hB x).mp hU
    exact ⟨y, hpy, hqe ▸ hqx⟩

end Intrinsic.Inquiry
