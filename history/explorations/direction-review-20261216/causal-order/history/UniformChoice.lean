import Matching

set_option autoImplicit false

namespace Intrinsic

universe u v w z

variable {H : Type u} {M : Type v}

/-!
# Uniform Choice and Its Indeterminacy from Forcing Answers

Over an arbitrary space `H : Type u` with an equivalence relation `R`, knowing from
an `R`-class that an `R`-invariant goal is forceable (`ForceMatches`) is weaker than
being able to pick a single action working across the whole class (`UniformFor`).
We characterize `UniformFor` both operationally (for any reading `q : H → X`) and
across all realizations of a fixed full forcing transformer `T`: `T` itself can
guarantee uniform choice only when every live `R`-class is a singleton, and otherwise
leaves uniform realizability undetermined whenever `T` preserves `R`-invariance.
-/

/-- Uniform action realizability along `R`: whenever an `R`-invariant goal `p` is
forceable at `x`, a single action `m : M` guarantees `p` at every `y` with `R x y`. -/
def UniformFor (r : M → H → H → Prop) (R : H → H → Prop) : Prop :=
  ∀ p, Invariant R p → ∀ x, Force r p x → ∃ m, ∀ y, R x y → Must (r m) p y

/-- Predicate-free matching criterion for uniform choice along `R`:
for every `x` and every action `m` live at `x`, there exists a single action `n`
(not necessarily equal to `m`) that is live at every `y` with `R x y` and whose
outcomes from every such `y` lie in the `R`-saturation of the `r m`-outcomes of `x`.
Compare `ForceMatches`, where `∃ n` appears inside `∀ y, R x y`. -/
def UniformMatches (r : M → H → H → Prop) (R : H → H → Prop) : Prop :=
  ∀ ⦃x m⦄, Live (r m) x →
    ∃ n, ∀ ⦃y⦄, R x y → Live (r n) y ∧ ∀ ⦃w⦄, r n y w → ∃ z, r m x z ∧ R z w

/-- For an equivalence relation `R`, `UniformFor r R` is equivalent to the
predicate-free criterion `UniformMatches r R`. The forward direction tests the
`R`-saturation `fun w => ∃ z, r m x z ∧ R z w` of the `r m`-successors of `x`. -/
theorem uniformFor_iff {r : M → H → H → Prop} {R : H → H → Prop} (he : Equivalence R) :
    UniformFor r R ↔ UniformMatches r R := by
  constructor
  · intro hu x m hlive
    let sat : H → Prop := fun w => ∃ z, r m x z ∧ R z w
    have hsat : Invariant R sat := fun _ _ hab =>
      ⟨fun ⟨z, hxz, hza⟩ => ⟨z, hxz, he.trans hza hab⟩,
       fun ⟨z, hxz, hzb⟩ => ⟨z, hxz, he.trans hzb (he.symm hab)⟩⟩
    have hfx : Force r sat x := ⟨m, hlive, fun z hxz => ⟨z, hxz, he.refl z⟩⟩
    rcases hu sat hsat x hfx with ⟨n, hn⟩
    exact ⟨n, fun {y} hxy =>
      let ⟨hlive', hall⟩ := hn y hxy
      ⟨hlive', fun {_} hyw => hall _ hyw⟩⟩
  · intro hm p hp x ⟨m, hlive, hall⟩
    rcases hm hlive with ⟨n, hn⟩
    refine ⟨n, fun y hxy => ?_⟩
    rcases hn hxy with ⟨hlive', hsub⟩
    exact ⟨hlive', fun w hyw =>
      let ⟨z, hxz, hzw⟩ := hsub hyw
      (hp hzw).mp (hall z hxz)⟩

/-- Direct comparison with `Matching.ForceMatches`: uniform choice (`∃ n, ∀ y`)
implies per-point matching (`∀ y, ∃ n`). -/
theorem forceMatches_of_uniformMatches {r : M → H → H → Prop} {R : H → H → Prop}
    (hu : UniformMatches r R) : ForceMatches r R :=
  fun _ _ hxy _ hlive =>
    let ⟨n, hn⟩ := hu hlive
    ⟨n, hn hxy⟩

/-- For an equivalence relation `R`, `UniformFor r R` implies `ForceMatches r R`. -/
theorem forceMatches_of_uniformFor {r : M → H → H → Prop} {R : H → H → Prop}
    (he : Equivalence R) (hu : UniformFor r R) : ForceMatches r R :=
  forceMatches_of_uniformMatches ((uniformFor_iff he).mp hu)

/-- For an equivalence relation `R`, `UniformFor r R` implies that `Force r`
preserves `R`-invariance on all predicates. -/
theorem invariant_force_of_uniformFor {r : M → H → H → Prop} {R : H → H → Prop}
    (he : Equivalence R) (hu : UniformFor r R) :
    ∀ p, Invariant R p → Invariant R (Force r p) :=
  (forceMatches_iff he).mp (forceMatches_of_uniformFor he hu)

/-- For an equivalence relation `R`, if every atomic question is `R`-invariant and
every forcing request `r a` satisfies `UniformFor (r a) R`, then the forcing
inquiry `Inquiry.force ask r` is `R`-stable. -/
theorem Inquiry.stable_force_of_uniformFor {A : Type w} {C : Type z}
    {ask : C → H → Prop} {r : A → M → H → H → Prop} {R : H → H → Prop}
    (he : Equivalence R)
    (hask : ∀ c, Invariant R (ask c)) (hu : ∀ a, UniformFor (r a) R) :
    (Inquiry.force ask r).Stable R :=
  (Inquiry.stable_force_iff he).mpr
    ⟨hask, fun a => forceMatches_of_uniformFor he (hu a)⟩

/-- Sufficient condition: for an equivalence relation `R`, if every individual action
`r m` matches `R`, then `UniformFor r R` holds (by keeping the same action `m`,
reusing `Matching.matches_iff_must`). -/
theorem uniformFor_of_matches {r : M → H → H → Prop} {R : H → H → Prop}
    (he : Equivalence R) (hm : ∀ m, Matches (r m) R) :
    UniformFor r R :=
  fun p hp _ ⟨m, hmx⟩ =>
    ⟨m, fun _ hxy => ((matches_iff_must he).mp (hm m) p hp hxy).mp hmx⟩

/-- Sufficient condition in predicate-free form: for an equivalence relation `R`,
if every action `r m` matches `R`, then `UniformMatches r R` holds. -/
theorem uniformMatches_of_matches {r : M → H → H → Prop} {R : H → H → Prop}
    (he : Equivalence R) (hm : ∀ m, Matches (r m) R) :
    UniformMatches r R :=
  (uniformFor_iff he).mp (uniformFor_of_matches he hm)

/-! ## Operational Meaning for an Arbitrary Reading `q : H → X` -/

/-- Operational characterization via a total `Option M` rule on `X`:
for any reading `q : H → X` (not necessarily surjective) and arbitrary `M`
(possibly empty), `UniformFor` for the kernel of `q` holds iff every
kernel-invariant goal `p` admits `π : X → Option M` that returns a guaranteeing
action at every state `y` sharing a reading with some state `x` where `p` is
forceable. -/
theorem uniformFor_ker_iff_option {X : Type w} (q : H → X) (r : M → H → H → Prop) :
    UniformFor r (fun x y => q x = q y) ↔
      ∀ p, Invariant (fun x y => q x = q y) p →
        ∃ π : X → Option M,
          ∀ x y, q x = q y → Force r p x →
            ∃ m, π (q y) = some m ∧ Must (r m) p y := by
  constructor
  · intro hu p hp
    open Classical in
    let π : X → Option M := fun u =>
      if h : ∃ z, q z = u ∧ Force r p z then
        some (Classical.choose (hu p hp (Classical.choose h) (Classical.choose_spec h).2))
      else none
    refine ⟨π, fun x y hxy hfx => ?_⟩
    have hy : ∃ z, q z = q y ∧ Force r p z := ⟨x, hxy, hfx⟩
    refine ⟨Classical.choose (hu p hp (Classical.choose hy) (Classical.choose_spec hy).2), ?_, ?_⟩
    · change (if h : ∃ z, q z = q y ∧ Force r p z then
        some (Classical.choose (hu p hp (Classical.choose h) (Classical.choose_spec h).2))
        else none) = _
      exact dif_pos hy
    · exact Classical.choose_spec
        (hu p hp (Classical.choose hy) (Classical.choose_spec hy).2)
        y (Classical.choose_spec hy).1
  · intro hopt p hp x hfx
    rcases hopt p hp with ⟨π, hπ⟩
    rcases hπ x x rfl hfx with ⟨m, hm, _⟩
    refine ⟨m, fun y hxy => ?_⟩
    rcases hπ x y hxy hfx with ⟨m', hm', hmust⟩
    have heq : m' = m := Option.some.inj (hm'.symm.trans (by rw [← hxy]; exact hm))
    exact heq ▸ hmust

/-- Exact decomposition at the boundary between knowing and acting uniformly:
for any reading `q : H → X`, `UniformFor` for the kernel of `q` holds iff both
(1) `ForceMatches` holds for the kernel of `q` (so `q` suffices to know whether a
kernel-invariant goal `p` is forceable), and (2) every kernel-invariant goal `p`
admits a rule `π : X → Option M` realizing `p` at every state where `Force r p`
holds. Without (1), testing `π` only at states satisfying `Force r p` would miss
states with the same reading where `Force r p` fails. -/
theorem uniformFor_ker_iff_forceMatches_and_option {X : Type w} (q : H → X)
    (r : M → H → H → Prop) :
    UniformFor r (fun x y => q x = q y) ↔
      ForceMatches r (fun x y => q x = q y) ∧
        ∀ p, Invariant (fun x y => q x = q y) p →
          ∃ π : X → Option M, ∀ x, Force r p x →
            ∃ m, π (q x) = some m ∧ Must (r m) p x := by
  have he : Equivalence (fun x y => q x = q y) := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  constructor
  · intro hu
    refine ⟨forceMatches_of_uniformFor he hu, fun p hp => ?_⟩
    rcases (uniformFor_ker_iff_option q r).mp hu p hp with ⟨π, hπ⟩
    exact ⟨π, fun x hfx => hπ x x rfl hfx⟩
  · rintro ⟨hfm, hopt⟩
    apply (uniformFor_ker_iff_option q r).mpr
    intro p hp
    rcases hopt p hp with ⟨π, hπ⟩
    exact ⟨π, fun x y hxy hfx => hπ y (((forceMatches_iff he).mp hfm p hp hxy).mp hfx)⟩

/-! ## Indeterminacy of Uniform Choice from the Full Forcing Transformer -/

/-- Existence of a uniformly realizable implementation for a full forcing transformer:
given an equivalence relation `R` on `H : Type u` and a monotone, strict transformer
`T : (H → Prop) → H → Prop`, there exists an action family `r : N → H → H → Prop`
(with `N : Type u`) satisfying `Force r = T` on all predicates and `UniformFor r R`
if and only if `T` preserves `R`-invariance on every `R`-invariant predicate.
In the backward direction, `ForceRel T` witnesses this by choosing the goal `p` itself
as the action. -/
theorem some_uniform_iff (T : (H → Prop) → H → Prop) {R : H → H → Prop}
    (he : Equivalence R) (hm : Monotone T) (hs : Strict T) :
    (∃ (N : Type u) (r : N → H → H → Prop), Force r = T ∧ UniformFor r R) ↔
      (∀ p, Invariant R p → Invariant R (T p)) := by
  constructor
  · rintro ⟨_, r, rfl, hu⟩
    exact invariant_force_of_uniformFor he hu
  · intro hinv
    refine ⟨H → Prop, ForceRel T, force_forceRel hm hs, ?_⟩
    intro p hp x hfx
    have hTpx : T p x := by
      rw [force_forceRel hm hs] at hfx
      exact hfx
    have hne : ∃ z, p z :=
      Classical.byContradiction fun hno =>
        hs x (hm (fun z hpz => hno ⟨z, hpz⟩) x hTpx)
    rcases hne with ⟨z₀, hpz₀⟩
    refine ⟨p, fun y hxy => ?_⟩
    exact ⟨⟨z₀, (hinv p hp hxy).mp hTpx, hpz₀⟩, fun _ h => h.2⟩

/-- Sufficient condition for uniform choice at any action-index universe `N : Type v`:
for any transformer `T : (H → Prop) → H → Prop` and relation `R` on `H : Type u`,
if every `R`-related pair `(x, y)` with `T (fun _ => True) x` collapses to `x = y`,
then every realization `r : N → H → H → Prop` with `Force r = T` satisfies
`UniformFor r R`. -/
theorem every_uniform_of_live_singleton {T : (H → Prop) → H → Prop} {R : H → H → Prop}
    (h : ∀ ⦃x y⦄, R x y → T (fun _ => True) x → x = y)
    (N : Type v) (r : N → H → H → Prop) (hr : Force r = T) :
    UniformFor r R := by
  subst hr
  intro p _ x hfx
  have hlive : Force r (fun _ => True) x :=
    monotone_force r (fun _ _ => trivial) x hfx
  rcases hfx with ⟨m, hmx⟩
  exact ⟨m, fun y hxy => h hxy hlive ▸ hmx⟩

/-- Universal realizability criterion for a full forcing transformer:
given an equivalence relation `R` on `H : Type u` and a monotone, strict transformer
`T : (H → Prop) → H → Prop`, every action family `r : N → H → H → Prop` (over
`N : Type u`, and in the backward direction over any `N : Type v` via
`every_uniform_of_live_singleton`) with `Force r = T` satisfies `UniformFor r R`
if and only if every `R`-class containing a point with `T (fun _ => True)` is a
singleton. -/
theorem every_uniform_iff (T : (H → Prop) → H → Prop) {R : H → H → Prop}
    (he : Equivalence R) (hm : Monotone T) (hs : Strict T) :
    (∀ (N : Type u) (r : N → H → H → Prop), Force r = T → UniformFor r R) ↔
      (∀ ⦃x y⦄, R x y → T (fun _ => True) x → x = y) := by
  constructor
  · intro hall
    let r : H × (H → Prop) → H → H → Prop :=
      fun ap x z => x = ap.1 ∧ ForceRel T ap.2 x z
    have hr : Force r = T := by
      have hstep : Force r = Force (ForceRel T) := by
        funext p x
        apply propext
        constructor
        · rintro ⟨⟨a, q⟩, ⟨z₀, rfl, hxz₀⟩, hmust⟩
          exact ⟨q, ⟨z₀, hxz₀⟩, fun z hxz => hmust z ⟨rfl, hxz⟩⟩
        · rintro ⟨q, ⟨z₀, hxz₀⟩, hmust⟩
          exact ⟨⟨x, q⟩, ⟨z₀, rfl, hxz₀⟩, fun z h => hmust z h.2⟩
      exact hstep.trans (force_forceRel hm hs)
    have hu : UniformFor r R := hall (H × (H → Prop)) r hr
    intro x y hxy htx
    have hfx : Force r (fun _ => True) x := by
      rw [hr]
      exact htx
    rcases hu (fun _ => True) (fun _ _ _ => Iff.rfl) x hfx with ⟨⟨a, q⟩, hmust⟩
    rcases (hmust x (he.refl x)).1 with ⟨_, hxa, _⟩
    rcases (hmust y hxy).1 with ⟨_, hya, _⟩
    exact hxa.trans hya.symm
  · intro h N r hr
    exact every_uniform_of_live_singleton h N r hr

/-- Exact indeterminacy boundary for uniform choice from a full forcing transformer:
given an equivalence relation `R` on `H : Type u` and a monotone, strict transformer
`T : (H → Prop) → H → Prop`, there exist two realizations `r₁ : N₁ → H → H → Prop`
and `r₂ : N₂ → H → H → Prop` (with `N₁, N₂ : Type u`) both yielding the exact same
full transformer `T` such that `UniformFor r₁ R` holds while `UniformFor r₂ R` fails,
if and only if `T` preserves `R`-invariance on all `R`-invariant predicates and some
non-singleton `R`-class contains a point satisfying `T (fun _ => True)`. -/
theorem uniform_undetermined_iff (T : (H → Prop) → H → Prop) {R : H → H → Prop}
    (he : Equivalence R) (hm : Monotone T) (hs : Strict T) :
    ((∃ (N₁ : Type u) (r₁ : N₁ → H → H → Prop), Force r₁ = T ∧ UniformFor r₁ R) ∧
     (∃ (N₂ : Type u) (r₂ : N₂ → H → H → Prop), Force r₂ = T ∧ ¬ UniformFor r₂ R)) ↔
      (∀ p, Invariant R p → Invariant R (T p)) ∧
        ∃ x y, R x y ∧ T (fun _ => True) x ∧ x ≠ y := by
  constructor
  · rintro ⟨hsome, N₂, r₂, hr₂, hnu⟩
    refine ⟨(some_uniform_iff T he hm hs).mp hsome, ?_⟩
    exact Classical.byContradiction fun hno =>
      hnu (every_uniform_of_live_singleton (fun x y hxy htx =>
        Classical.byContradiction fun hne => hno ⟨x, y, hxy, htx, hne⟩) N₂ r₂ hr₂)
  · rintro ⟨hinv, x, y, hxy, htx, hne⟩
    refine ⟨(some_uniform_iff T he hm hs).mpr hinv, ?_⟩
    exact Classical.byContradiction fun hno =>
      hne ((every_uniform_iff T he hm hs).mp (fun N r hr =>
        Classical.byContradiction fun hnu => hno ⟨N, r, hr, hnu⟩) hxy htx)

end Intrinsic
