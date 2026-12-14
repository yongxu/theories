import Inquiry
import Transformers

set_option autoImplicit false

namespace Intrinsic

universe u v w z

variable {H : Type u} {A : Type v} {C : Type w} {M : Type z}

/-!
# Relational Matching and Stability of Modal Inquiries

Over an arbitrary space `H : Type u` and an equivalence relation `R : H → H → Prop`,
we characterize when modal transformers preserve `R`-invariance and induce stable
inquiries. For a single transition relation, stability of `May`, `Every`, and `Must`
all reduce to `Matches r R` and therefore yield the same indistinguishability
relation `Same`. For a forcing action family, stability of `Force r` reduces to
`ForceMatches r R`, where the witnessing action may vary across an `R`-class
(uniform action selection across an `R`-class is studied separately in
`UniformChoice`).
-/

/-- One-sided step-matching of a transition relation `r` along `R`:
whenever `R x y` and `r x z`, `y` has an `r`-successor `w` with `R z w`. -/
def Matches (r R : H → H → Prop) : Prop :=
  ∀ ⦃x y⦄, R x y → ∀ ⦃z⦄, r x z → ∃ w, r y w ∧ R z w

/-- Matching condition for a forcing action family `r : M → H → H → Prop` along `R`:
whenever `R x y` and `m` is live at `x`, there exists some (possibly different) action `n`
live at `y` whose outcomes from `y` all lie in the `R`-saturation of the `r m`-outcomes
of `x` (inclusion of `R`-classes suffices; `n` need not equal `m`). -/
def ForceMatches (r : M → H → H → Prop) (R : H → H → Prop) : Prop :=
  ∀ ⦃x y⦄, R x y → ∀ ⦃m⦄, Live (r m) x →
    ∃ n, Live (r n) y ∧ ∀ ⦃w⦄, r n y w → ∃ z, r m x z ∧ R z w

private theorem invariant_class {R : H → H → Prop} (he : Equivalence R) (z : H) :
    Invariant R (R z) :=
  fun _ _ hab =>
    ⟨fun hza => he.trans hza hab, fun hzb => he.trans hzb (he.symm hab)⟩

private theorem invariant_not_class {R : H → H → Prop} (he : Equivalence R) (z : H) :
    Invariant R (fun u => ¬ R z u) :=
  fun _ _ hab =>
    ⟨fun hna hzb => hna (he.trans hzb (he.symm hab)),
     fun hnb hza => hnb (he.trans hza hab)⟩

/-- For an equivalence relation `R`, `May r` preserves `R`-invariance on all
predicates if and only if `r` matches `R`. -/
theorem matches_iff {r R : H → H → Prop} (he : Equivalence R) :
    Matches r R ↔ ∀ p, Invariant R p → Invariant R (May r p) := by
  constructor
  · intro hm p hp
    have hdir : ∀ ⦃x y⦄, R x y → May r p x → May r p y := by
      rintro x y hxy ⟨z, hxz, hpz⟩
      rcases hm hxy hxz with ⟨w, hyw, hzw⟩
      exact ⟨w, hyw, (hp hzw).mp hpz⟩
    intro x y hxy
    exact ⟨hdir hxy, hdir (he.symm hxy)⟩
  · intro h x y hxy z hxz
    exact (h (R z) (invariant_class he z) hxy).mp ⟨z, hxz, he.refl z⟩

/-- For an equivalence relation `R`, `Every r` preserves `R`-invariance on all
predicates if and only if `r` matches `R`. Since `Every r` holds vacuously at
dead points, testing `fun u => ¬ R z u` suffices directly. -/
theorem matches_iff_every {r R : H → H → Prop} (he : Equivalence R) :
    Matches r R ↔ ∀ p, Invariant R p → Invariant R (Every r p) := by
  constructor
  · intro hm p hp
    have hdir : ∀ ⦃x y⦄, R x y → Every r p x → Every r p y := by
      intro x y hxy hx w hyw
      rcases hm (he.symm hxy) hyw with ⟨z, hxz, hwz⟩
      exact (hp hwz).mpr (hx z hxz)
    intro x y hxy
    exact ⟨hdir hxy, hdir (he.symm hxy)⟩
  · intro h x y hxy z hxz
    exact Classical.byContradiction fun hno =>
      have hevY : Every r (fun u => ¬ R z u) y := fun w hyw hzw => hno ⟨w, hyw, hzw⟩
      ((h _ (invariant_not_class he z) hxy).mpr hevY) z hxz (he.refl z)

/-- For an equivalence relation `R`, `Must r` preserves `R`-invariance on all
predicates if and only if `r` matches `R`. Because `Must r` explicitly requires
`Live r`, the backward direction first tests `fun _ => True` to transfer `Live r`
from `x` to `y`, then tests `fun u => ¬ R z u`. -/
theorem matches_iff_must {r R : H → H → Prop} (he : Equivalence R) :
    Matches r R ↔ ∀ p, Invariant R p → Invariant R (Must r p) := by
  constructor
  · intro hm p hp x y hxy
    have hlive : Live r x ↔ Live r y :=
      ⟨fun ⟨z, hxz⟩ => let ⟨w, hyw, _⟩ := hm hxy hxz; ⟨w, hyw⟩,
       fun ⟨w, hyw⟩ => let ⟨z, hxz, _⟩ := hm (he.symm hxy) hyw; ⟨z, hxz⟩⟩
    have hev : Every r p x ↔ Every r p y := (matches_iff_every he).mp hm p hp hxy
    exact ⟨fun ⟨hl, hv⟩ => ⟨hlive.mp hl, hev.mp hv⟩,
           fun ⟨hl, hv⟩ => ⟨hlive.mpr hl, hev.mpr hv⟩⟩
  · intro h x y hxy z hxz
    have hliveY : Live r y :=
      ((h (fun _ => True) (fun _ _ _ => Iff.rfl) hxy).mp ⟨⟨z, hxz⟩, fun _ _ => trivial⟩).1
    exact Classical.byContradiction fun hno =>
      have hmustY : Must r (fun u => ¬ R z u) y :=
        ⟨hliveY, fun w hyw hzw => hno ⟨w, hyw, hzw⟩⟩
      ((h _ (invariant_not_class he z) hxy).mpr hmustY).2 z hxz (he.refl z)

/-- For an equivalence relation `R`, `Force r` preserves `R`-invariance on all
predicates if and only if `ForceMatches r R` holds. The backward direction tests
the `R`-saturation `fun w => ∃ z, r m x z ∧ R z w` of all `r m`-successors of `x`.
Knowing `Force r p` is `R`-invariant guarantees only some working action `n` at
each `R`-equivalent point `y`, not that the same action `m` works throughout the class. -/
theorem forceMatches_iff {r : M → H → H → Prop} {R : H → H → Prop} (he : Equivalence R) :
    ForceMatches r R ↔ ∀ p, Invariant R p → Invariant R (Force r p) := by
  constructor
  · intro hm p hp
    have hdir : ∀ ⦃x y⦄, R x y → Force r p x → Force r p y := by
      rintro x y hxy ⟨m, hlive, hall⟩
      rcases hm hxy hlive with ⟨n, hlive', hsub⟩
      exact ⟨n, hlive', fun w hyw =>
        let ⟨z, hxz, hzw⟩ := hsub hyw
        (hp hzw).mp (hall z hxz)⟩
    intro x y hxy
    exact ⟨hdir hxy, hdir (he.symm hxy)⟩
  · intro h x y hxy m hlive
    let sat : H → Prop := fun w => ∃ z, r m x z ∧ R z w
    have hsat : Invariant R sat := fun _ _ hab =>
      ⟨fun ⟨z, hxz, hza⟩ => ⟨z, hxz, he.trans hza hab⟩,
       fun ⟨z, hxz, hzb⟩ => ⟨z, hxz, he.trans hzb (he.symm hab)⟩⟩
    have hfx : Force r sat x := ⟨m, hlive, fun z hxz => ⟨z, hxz, he.refl z⟩⟩
    rcases (h sat hsat hxy).mp hfx with ⟨n, hlive', hall⟩
    exact ⟨n, hlive', fun {_} hyw => hall _ hyw⟩

/-- Sufficient condition (requiring only symmetry of `R`): if every individual choice
`r m` matches `R`, then `ForceMatches r R` holds by reusing the same action `n = m`.
The converse does not hold in general, since `ForceMatches` permits switching actions
and requires only inclusion of `R`-classes of outcomes. -/
theorem forceMatches_of_matches {r : M → H → H → Prop} {R : H → H → Prop}
    (hsym : ∀ ⦃a b⦄, R a b → R b a) (hm : ∀ m, Matches (r m) R) :
    ForceMatches r R := by
  intro x y hxy m ⟨z₀, hxz₀⟩
  rcases hm m hxy hxz₀ with ⟨w₀, hyw₀, _⟩
  refine ⟨m, ⟨w₀, hyw₀⟩, fun {w} hyw => ?_⟩
  rcases hm m (hsym hxy) hyw with ⟨z, hxz, hwz⟩
  exact ⟨z, hxz, hsym hwz⟩

namespace Inquiry

/-- Inquiry whose operations are existential reachability `May (r a)` along `r : A → H → H → Prop`. -/
def may (ask : C → H → Prop) (r : A → H → H → Prop) : Inquiry H C A :=
  ⟨ask, fun a => May (r a)⟩

/-- Inquiry whose operations are universal consequence `Every (r a)` along `r : A → H → H → Prop`. -/
def every (ask : C → H → Prop) (r : A → H → H → Prop) : Inquiry H C A :=
  ⟨ask, fun a => Every (r a)⟩

/-- Inquiry whose operations are non-vacuous guarantees `Must (r a)` along `r : A → H → H → Prop`. -/
def must (ask : C → H → Prop) (r : A → H → H → Prop) : Inquiry H C A :=
  ⟨ask, fun a => Must (r a)⟩

/-- Inquiry whose operations are forcing transformers `Force (r a)` for action families
`r : A → M → H → H → Prop`. -/
def force (ask : C → H → Prop) (r : A → M → H → H → Prop) : Inquiry H C A :=
  ⟨ask, fun a => Force (r a)⟩

/-- For an equivalence relation `R`, `may ask r` is `R`-stable iff every atomic question
is `R`-invariant and every transition relation `r a` matches `R`. -/
theorem stable_may_iff {ask : C → H → Prop} {r : A → H → H → Prop} {R : H → H → Prop}
    (he : Equivalence R) :
    (may ask r).Stable R ↔ (∀ c, Invariant R (ask c)) ∧ ∀ a, Matches (r a) R :=
  ⟨fun ⟨hask, hpre⟩ => ⟨hask, fun a => (matches_iff he).mpr (hpre a)⟩,
   fun ⟨hask, hmatch⟩ => ⟨hask, fun a => (matches_iff he).mp (hmatch a)⟩⟩

/-- For an equivalence relation `R`, `every ask r` is `R`-stable iff every atomic question
is `R`-invariant and every transition relation `r a` matches `R`. -/
theorem stable_every_iff {ask : C → H → Prop} {r : A → H → H → Prop} {R : H → H → Prop}
    (he : Equivalence R) :
    (every ask r).Stable R ↔ (∀ c, Invariant R (ask c)) ∧ ∀ a, Matches (r a) R :=
  ⟨fun ⟨hask, hpre⟩ => ⟨hask, fun a => (matches_iff_every he).mpr (hpre a)⟩,
   fun ⟨hask, hmatch⟩ => ⟨hask, fun a => (matches_iff_every he).mp (hmatch a)⟩⟩

/-- For an equivalence relation `R`, `must ask r` is `R`-stable iff every atomic question
is `R`-invariant and every transition relation `r a` matches `R`. -/
theorem stable_must_iff {ask : C → H → Prop} {r : A → H → H → Prop} {R : H → H → Prop}
    (he : Equivalence R) :
    (must ask r).Stable R ↔ (∀ c, Invariant R (ask c)) ∧ ∀ a, Matches (r a) R :=
  ⟨fun ⟨hask, hpre⟩ => ⟨hask, fun a => (matches_iff_must he).mpr (hpre a)⟩,
   fun ⟨hask, hmatch⟩ => ⟨hask, fun a => (matches_iff_must he).mp (hmatch a)⟩⟩

/-- Two inquiries that share the same stable equivalence relations induce the exact same
indistinguishability relation `Same` (by `stable_same` and `coarsest`, which rely on
`Generated` closing under negation and arbitrary conjunctions). -/
theorem same_iff_of_stable_equiv {F G : Inquiry H C A}
    (h : ∀ R, Equivalence R → (F.Stable R ↔ G.Stable R)) {x y : H} :
    F.Same x y ↔ G.Same x y :=
  ⟨fun hxy => G.coarsest ((h F.Same F.same_equiv).mp F.stable_same) hxy,
   fun hxy => F.coarsest ((h G.Same G.same_equiv).mpr G.stable_same) hxy⟩

/-- Under negation and arbitrary conjunctions (`Inquiry.Generated`), `every ask r`
and `may ask r` induce the same indistinguishability relation `Same`. -/
theorem same_every_iff_may {ask : C → H → Prop} {r : A → H → H → Prop} {x y : H} :
    (every ask r).Same x y ↔ (may ask r).Same x y :=
  same_iff_of_stable_equiv fun _ he =>
    (stable_every_iff he).trans (stable_may_iff he).symm

/-- Under negation and arbitrary conjunctions (`Inquiry.Generated`), `must ask r`
and `may ask r` induce the same indistinguishability relation `Same`. -/
theorem same_must_iff_may {ask : C → H → Prop} {r : A → H → H → Prop} {x y : H} :
    (must ask r).Same x y ↔ (may ask r).Same x y :=
  same_iff_of_stable_equiv fun _ he =>
    (stable_must_iff he).trans (stable_may_iff he).symm

/-- Per-request characterization of stability for a forcing inquiry: for an equivalence
relation `R`, `force ask r` is `R`-stable iff every atomic question is `R`-invariant
and every forcing request `r a` satisfies `ForceMatches (r a) R`. -/
theorem stable_force_iff {ask : C → H → Prop} {r : A → M → H → H → Prop} {R : H → H → Prop}
    (he : Equivalence R) :
    (force ask r).Stable R ↔ (∀ c, Invariant R (ask c)) ∧ ∀ a, ForceMatches (r a) R :=
  ⟨fun ⟨hask, hpre⟩ => ⟨hask, fun a => (forceMatches_iff he).mpr (hpre a)⟩,
   fun ⟨hask, hmatch⟩ => ⟨hask, fun a => (forceMatches_iff he).mp (hmatch a)⟩⟩

/-- Sufficient condition for stability of `force ask r`: for an equivalence relation `R`,
if every atomic question is `R`-invariant and every concrete choice `r a m` matches `R`,
then `force ask r` is `R`-stable. -/
theorem stable_force_of_matches {ask : C → H → Prop} {r : A → M → H → H → Prop}
    {R : H → H → Prop} (he : Equivalence R)
    (hask : ∀ c, Invariant R (ask c)) (hm : ∀ a m, Matches (r a m) R) :
    (force ask r).Stable R :=
  (stable_force_iff he).mpr
    ⟨hask, fun a => forceMatches_of_matches (fun {_ _} => he.symm) (hm a)⟩

end Inquiry

end Intrinsic
