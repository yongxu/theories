import Inquiry

set_option autoImplicit false

namespace Intrinsic.Inquiry

universe u v z w r

variable {H : Type u} {X : Type v} {Y : Type z} {C : Type w} {I : Type r} (F : Inquiry H C I)

/-- `F` descends along `q : H → X` to `G : Inquiry X C I` when every atomic question
of `G` pulls back along `q` to the corresponding atomic question of `F`, and every
operation `G.pre i` commutes with pullback of predicates along `q`. -/
def Descends (q : H → X) (G : Inquiry X C I) : Prop :=
  (∀ c x, G.ask c (q x) ↔ F.ask c x) ∧
  ∀ i (p : X → Prop) x, G.pre i p (q x) ↔ F.pre i (fun y => p (q y)) x

/-- Composition of descents: if `F` descends along `q : H → X` to `G` and `G` descends
along `r : X → Y` to `K`, then `F` descends along `r ∘ q` to `K`. -/
theorem descends_comp {q : H → X} {r : X → Y}
    {G : Inquiry X C I} {K : Inquiry Y C I}
    (hq : F.Descends q G) (hr : G.Descends r K) :
    F.Descends (fun x => r (q x)) K :=
  ⟨fun c x => (hr.1 c (q x)).trans (hq.1 c x),
   fun i p x => (hr.2 i p (q x)).trans (hq.2 i (fun u => p (r u)) x)⟩

/-- Left cancellation of descent along a surjection: if `q : H → X` is surjective,
`F` descends along `q` to `G`, and `F` descends along `r ∘ q` to `K`, then `G`
descends along `r : X → Y` to `K`. -/
theorem descends_of_comp {q : H → X} {r : X → Y}
    {G : Inquiry X C I} {K : Inquiry Y C I}
    (honto : ∀ u, ∃ x, q x = u)
    (hq : F.Descends q G) (hcomp : F.Descends (fun x => r (q x)) K) :
    G.Descends r K := by
  constructor
  · intro c u
    let ⟨x, hx⟩ := honto u
    subst hx
    exact (hcomp.1 c x).trans (hq.1 c x).symm
  · intro i p u
    let ⟨x, hx⟩ := honto u
    subst hx
    exact (hcomp.2 i p x).trans (hq.2 i (fun v => p (r v)) x).symm

/-- Canonical pushforward inquiry along `q : H → X` defined via existential
representatives (no choice). -/
private def push (q : H → X) : Inquiry X C I where
  ask c u := ∃ x, q x = u ∧ F.ask c x
  pre i p u := ∃ x, q x = u ∧ F.pre i (fun y => p (q y)) x

private theorem descends_push {q : H → X} (h : F.Stable (fun x y => q x = q y)) :
    F.Descends q (F.push q) := by
  constructor
  · intro c x
    exact ⟨fun ⟨y, hy, hya⟩ => (h.1 c hy).mp hya, fun hxa => ⟨x, rfl, hxa⟩⟩
  · intro i p x
    constructor
    · intro ⟨y, hy, hyp⟩
      have hinv : Invariant (fun a b => q a = q b) (fun z => p (q z)) := by
        intro a b hab
        show p (q a) ↔ p (q b)
        rw [hab]
      exact (h.2 i (fun z => p (q z)) hinv hy).mp hyp
    · intro hxp
      exact ⟨x, rfl, hxp⟩

/-- If `F` descends along an arbitrary map `q : H → X` to some `G`, then the kernel
relation `fun x y => q x = q y` is `F`-stable. -/
theorem stable_of_descends {q : H → X} {G : Inquiry X C I} (h : F.Descends q G) :
    F.Stable (fun x y => q x = q y) := by
  constructor
  · intro c x y hxy
    have hx := h.1 c x
    have hy := h.1 c y
    rw [hxy] at hx
    exact hx.symm.trans hy
  · intro i p hp x y hxy
    let p' : X → Prop := fun u => ∃ z, q z = u ∧ p z
    have hpeq : (fun z => p' (q z)) = p := by
      funext z
      apply propext
      exact ⟨fun ⟨w, hw, hpw⟩ => (hp hw).mp hpw, fun hpz => ⟨z, rfl, hpz⟩⟩
    have hx : G.pre i p' (q x) ↔ F.pre i p x := hpeq ▸ h.2 i p' x
    have hy : G.pre i p' (q y) ↔ F.pre i p y := hpeq ▸ h.2 i p' y
    rw [hxy] at hx
    exact hx.symm.trans hy

/-- Descent criterion for an arbitrary map `q : H → X` (no surjectivity assumed):
there exists `G : Inquiry X C I` with `F.Descends q G` if and only if the kernel
relation `fun x y => q x = q y` is `F`-stable. -/
theorem exists_descends_iff_stable (q : H → X) :
    (∃ G : Inquiry X C I, F.Descends q G) ↔ F.Stable (fun x y => q x = q y) :=
  ⟨fun ⟨_, hG⟩ => F.stable_of_descends hG, fun h => ⟨F.push q, F.descends_push h⟩⟩

/-- Uniqueness of the descended inquiry on a quotient: if `q : H → X` is surjective
and `F` descends along `q` to both `G₁` and `G₂`, then `G₁ = G₂`. -/
theorem descends_unique {q : H → X} (hq : ∀ u, ∃ x, q x = u)
    {G₁ G₂ : Inquiry X C I} (h₁ : F.Descends q G₁) (h₂ : F.Descends q G₂) :
    G₁ = G₂ := by
  cases G₁ with
  | mk ask₁ pre₁ =>
    cases G₂ with
    | mk ask₂ pre₂ =>
      congr
      · funext c u
        let ⟨x, hx⟩ := hq u
        subst hx
        exact propext ((h₁.1 c x).trans (h₂.1 c x).symm)
      · funext i p u
        let ⟨x, hx⟩ := hq u
        subst hx
        exact propext ((h₁.2 i p x).trans (h₂.2 i p x).symm)

/-- When `F` descends along `q : H → X` to `G`, the pullback along `q` of every
`G`-generated predicate is `F`-generated (no surjectivity of `q` assumed). -/
theorem generated_pullback {q : H → X} {G : Inquiry X C I} (h : F.Descends q G)
    {p : X → Prop} (hp : G.Generated p) : F.Generated (fun x => p (q x)) := by
  induction hp with
  | atom c =>
    have heq : (fun x => G.ask c (q x)) = F.ask c :=
      funext fun x => propext (h.1 c x)
    exact heq ▸ Generated.atom c
  | neg _ ih =>
    exact Generated.neg ih
  | pre i _ ih =>
    rename_i p' _
    have heq : (fun x => G.pre i p' (q x)) = F.pre i (fun y => p' (q y)) :=
      funext fun x => propext (h.2 i p' x)
    exact heq ▸ Generated.pre i ih
  | all B _ ih =>
    let B' : (H → Prop) → Prop := fun r => ∃ p', B p' ∧ r = fun x => p' (q x)
    have hgen : F.Generated (fun x => ∀ r, B' r → r x) :=
      Generated.all B' fun _ ⟨p', hp', hr⟩ => hr ▸ ih p' hp'
    have heq : (fun x => ∀ r, B' r → r x) = (fun x => ∀ p', B p' → p' (q x)) := by
      funext x
      apply propext
      exact ⟨fun hx p' hp' => hx (fun y => p' (q y)) ⟨p', hp', rfl⟩,
             fun hx _ ⟨p', hp', hr⟩ => hr ▸ hx p' hp'⟩
    exact heq ▸ hgen

/-- Conversely, when `F` descends along `q : H → X` to `G`, every `F`-generated
predicate is the pullback along `q` of some `G`-generated predicate (constructed
without choice or surjectivity of `q`). -/
theorem exists_generated_pullback {q : H → X} {G : Inquiry X C I} (h : F.Descends q G)
    {p : H → Prop} (hp : F.Generated p) :
    ∃ p' : X → Prop, G.Generated p' ∧ (fun x => p' (q x)) = p := by
  induction hp with
  | atom c =>
    exact ⟨G.ask c, Generated.atom c, funext fun x => propext (h.1 c x)⟩
  | neg _ ih =>
    let ⟨p', hp', heq⟩ := ih
    refine ⟨fun u => ¬ p' u, Generated.neg hp', ?_⟩
    funext x
    dsimp only
    rw [congrFun heq x]
  | pre i _ ih =>
    let ⟨p', hp', heq⟩ := ih
    refine ⟨G.pre i p', Generated.pre i hp', ?_⟩
    funext x
    apply propext
    exact (h.2 i p' x).trans (by rw [heq])
  | all B _ ih =>
    let B' : (X → Prop) → Prop :=
      fun r' => G.Generated r' ∧ ∃ r, B r ∧ (fun x => r' (q x)) = r
    refine ⟨fun u => ∀ r', B' r' → r' u, Generated.all B' (fun _ hr' => hr'.1), ?_⟩
    funext x
    apply propext
    constructor
    · intro hx r hr
      let ⟨r', hr', heq⟩ := ih r hr
      have hrx : r' (q x) := hx r' ⟨hr', r, hr, heq⟩
      rw [congrFun heq x] at hrx
      exact hrx
    · intro hx r' ⟨_, r, hr, heq⟩
      rw [congrFun heq x]
      exact hx r hr

/-- Characterization of `F`-generated predicates under descent: `p : H → Prop` is
`F`-generated if and only if it is the pullback along `q` of a `G`-generated predicate. -/
theorem generated_iff_pullback {q : H → X} {G : Inquiry X C I} (h : F.Descends q G)
    (p : H → Prop) :
    F.Generated p ↔ ∃ p' : X → Prop, G.Generated p' ∧ (fun x => p' (q x)) = p :=
  ⟨F.exists_generated_pullback h, fun ⟨_, hp', heq⟩ => heq ▸ F.generated_pullback h hp'⟩

/-- Descent preserves and reflects indistinguishability: for any `q : H → X` and
`G : Inquiry X C I` with `F.Descends q G`, `F.Same x y ↔ G.Same (q x) (q y)`. -/
theorem same_iff_of_descends {q : H → X} {G : Inquiry X C I} (h : F.Descends q G)
    {x y : H} : F.Same x y ↔ G.Same (q x) (q y) := by
  constructor
  · intro hxy p' hp'
    exact hxy (fun z => p' (q z)) (F.generated_pullback h hp')
  · intro hxy p hp
    let ⟨p', hp', heq⟩ := F.exists_generated_pullback h hp
    rw [← congrFun heq x, ← congrFun heq y]
    exact hxy p' hp'

/-- The canonical effective state space of `F`: the quotient of `H` by `F.Same`. -/
abbrev State := Quotient F.setoid

/-- The quotient projection from histories `H` to effective states `F.State`. -/
def state (x : H) : F.State := Quotient.mk F.setoid x

/-- Two histories map to the same effective state if and only if they are `F.Same`. -/
theorem state_eq {x y : H} : F.state x = F.state y ↔ F.Same x y :=
  ⟨@Quotient.exact H F.setoid x y, @Quotient.sound H F.setoid x y⟩

/-- Every effective state in `F.State` has a representative in `H`. -/
theorem state_onto (s : F.State) : ∃ x, F.state x = s :=
  Quotient.exists_rep s

/-- The reduced inquiry on `F.State`, defined by existential representatives without
choosing representatives. -/
def reduced : Inquiry F.State C I where
  ask c s := ∃ x, F.state x = s ∧ F.ask c x
  pre i p s := ∃ x, F.state x = s ∧ F.pre i (fun y => p (F.state y)) x

/-- `F` descends along `F.state` to `F.reduced`. -/
theorem reduced_exact : F.Descends F.state F.reduced := by
  have hinv : ∀ p, Invariant (fun x y => F.state x = F.state y) p ↔ Invariant F.Same p :=
    fun p => ⟨fun hp _ _ hxy => hp (F.state_eq.mpr hxy),
              fun hp _ _ hxy => hp (F.state_eq.mp hxy)⟩
  have hstab : F.Stable (fun x y => F.state x = F.state y) :=
    ⟨fun c => (hinv _).mpr (F.stable_same.1 c),
     fun i p hp => (hinv _).mpr (F.stable_same.2 i p ((hinv p).mp hp))⟩
  exact F.descends_push hstab

/-- `F.reduced` is the unique inquiry on `F.State` to which `F` descends along `F.state`. -/
theorem reduced_unique {G : Inquiry F.State C I} (h : F.Descends F.state G) :
    G = F.reduced :=
  F.descends_unique F.state_onto h F.reduced_exact

/-- Indistinguishability in `F.reduced` coincides with equality on `F.State`. -/
theorem reduced_same_iff_eq {s t : F.State} : F.reduced.Same s t ↔ s = t := by
  constructor
  · intro hst
    let ⟨x, hx⟩ := F.state_onto s
    let ⟨y, hy⟩ := F.state_onto t
    subst hx
    subst hy
    exact F.state_eq.mpr ((F.same_iff_of_descends F.reduced_exact).mpr hst)
  · intro hst
    subst hst
    exact F.reduced.same_equiv.refl s

/-- Universal property of the coarsest quotient `F.reduced`: whenever `q : H → X` is
surjective and `F` descends along `q` to `G`, there exists a unique map
`r : X → F.State` satisfying `∀ x, r (q x) = F.state x`, and `G` descends along `r`
to `F.reduced`. -/
theorem coarsest_factor {q : H → X} (hq : ∀ u, ∃ x, q x = u)
    {G : Inquiry X C I} (hG : F.Descends q G) :
    ∃ r : X → F.State,
      (∀ x, r (q x) = F.state x) ∧
      G.Descends r F.reduced ∧
      ∀ r' : X → F.State, (∀ x, r' (q x) = F.state x) → r' = r := by
  let r : X → F.State := fun u => F.state (Classical.choose (hq u))
  have hr : ∀ x, r (q x) = F.state x := by
    intro x
    have hker : q (Classical.choose (hq (q x))) = q x :=
      Classical.choose_spec (hq (q x))
    exact F.state_eq.mpr (F.coarsest (F.stable_of_descends hG) hker)
  have hcomp : F.Descends (fun x => r (q x)) F.reduced := by
    have hfun : (fun x => r (q x)) = F.state := funext hr
    exact hfun ▸ F.reduced_exact
  have hdesc : G.Descends r F.reduced := F.descends_of_comp hq hG hcomp
  refine ⟨r, hr, hdesc, ?_⟩
  intro r' hr'
  funext u
  let ⟨x, hx⟩ := hq u
  subst hx
  exact (hr' x).trans (hr x).symm

end Intrinsic.Inquiry
