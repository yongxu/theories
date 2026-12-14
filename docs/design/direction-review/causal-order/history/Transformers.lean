set_option autoImplicit false

namespace Intrinsic

universe u v w

variable {H : Type u} {M : Type v}

/-!
# Predicate Transformers Realized by Transitions and Choices

Over an arbitrary space `H : Type u`, we ask which predicate transformers
`T : (H → Prop) → H → Prop` arise from a single transition relation (`May r`),
from a family of live actions (`Force r`), or from both at once. Complete
additivity characterizes `May` uniquely via singleton evaluation `Edge T`, while
monotonicity and strictness characterize `Force` via the canonical family
`ForceRel T`; comparing the two yields the exact condition under which `Force r`
collapses to `May`.
-/

/-- Existential (angelic) reachability along a relation `r`:
from `x`, there exists an `r`-successor `y` satisfying `p`. -/
def May (r : H → H → Prop) (p : H → Prop) (x : H) : Prop :=
  ∃ y, r x y ∧ p y

/-- Universal (box) consequence along a relation `r`:
every `r`-successor `y` of `x` satisfies `p`.
Note that at a dead point (`¬ Live r x`), `Every r p x` holds vacuously for all `p`. -/
def Every (r : H → H → Prop) (p : H → Prop) (x : H) : Prop :=
  ∀ y, r x y → p y

/-- Liveness of a relation `r` at `x`: `r` has at least one outcome from `x`. -/
def Live (r : H → H → Prop) (x : H) : Prop :=
  ∃ y, r x y

/-- Non-vacuous guarantee along a single action `r`:
`r` is live at `x` and every `r`-outcome of `x` satisfies `p`. -/
def Must (r : H → H → Prop) (p : H → Prop) (x : H) : Prop :=
  Live r x ∧ Every r p x

/-- Choice-and-outcome forcing for an action family `r : M → H → H → Prop`:
there exists an action `m : M` that is live at `x` and guarantees `p` on all
of its outcomes from `x`. -/
def Force (r : M → H → H → Prop) (p : H → Prop) (x : H) : Prop :=
  ∃ m, Must (r m) p x

/-- Singleton evaluation of a predicate transformer `T`:
`Edge T x y` holds iff `T` accepts the singleton predicate `{y}` at `x`. -/
def Edge (T : (H → Prop) → H → Prop) (x y : H) : Prop :=
  T (fun z => z = y) x

/-- Complete additivity of `T`: for every family `B : (H → Prop) → Prop` of
predicates (including the empty family) and every `x : H`, `T` preserves the
arbitrary union `fun z => ∃ p, B p ∧ p z`. -/
def Additive (T : (H → Prop) → H → Prop) : Prop :=
  ∀ (B : (H → Prop) → Prop) x,
    T (fun z => ∃ p, B p ∧ p z) x ↔ ∃ p, B p ∧ T p x

/-- Monotonicity of a predicate transformer `T` with respect to predicate inclusion. -/
def Monotone (T : (H → Prop) → H → Prop) : Prop :=
  ∀ ⦃p q : H → Prop⦄, (∀ z, p z → q z) → ∀ x, T p x → T q x

/-- Strictness of a predicate transformer `T`: `T` never accepts the empty
predicate `fun _ => False` at any `x : H`. -/
def Strict (T : (H → Prop) → H → Prop) : Prop :=
  ∀ x, ¬ T (fun _ => False) x

/-! ## Boundary between `Every` and `Must` -/

/-- `Every r` accepts the empty predicate at `x` if and only if `r` is not live at `x`.
This explains why `Must` requires `Live r x` so dead/failed actions cannot serve as guarantees. -/
theorem every_empty_iff_not_live (r : H → H → Prop) (x : H) :
    Every r (fun _ => False) x ↔ ¬ Live r x :=
  ⟨fun h ⟨y, hxy⟩ => h y hxy, fun h y hxy => h ⟨y, hxy⟩⟩

/-! ## Characterization of `May` (Complete Additivity) -/

/-- Evaluating `May r` on singleton predicates recovers the relation `r` identically. -/
theorem edge_may (r : H → H → Prop) : Edge (May r) = r := by
  funext x y
  apply propext
  constructor
  · rintro ⟨z, hxz, rfl⟩
    exact hxz
  · intro hxy
    exact ⟨y, hxy, rfl⟩

/-- Any completely additive transformer `T` is reconstructed as `May (Edge T)`,
by expanding each predicate `p` as the union of its singletons. -/
theorem may_edge {T : (H → Prop) → H → Prop} (h : Additive T) : May (Edge T) = T := by
  funext p x
  apply propext
  have hp : p = fun z => ∃ q, (∃ y, p y ∧ q = fun w => w = y) ∧ q z := by
    funext z
    apply propext
    constructor
    · intro hpz
      exact ⟨fun w => w = z, ⟨z, hpz, rfl⟩, rfl⟩
    · rintro ⟨q, ⟨y, hpy, rfl⟩, rfl⟩
      exact hpy
  constructor
  · rintro ⟨y, hxy, hpy⟩
    rw [hp]
    exact (h _ x).mpr ⟨fun w => w = y, ⟨y, hpy, rfl⟩, hxy⟩
  · intro hTx
    rw [hp] at hTx
    rcases (h _ x).mp hTx with ⟨q, ⟨y, hpy, rfl⟩, hqy⟩
    exact ⟨y, hqy, hpy⟩

/-- Every existential transformer `May r` preserves arbitrary unions (including empty). -/
theorem additive_may (r : H → H → Prop) : Additive (May r) := by
  intro B x
  constructor
  · rintro ⟨y, hxy, p, hBp, hpy⟩
    exact ⟨p, hBp, y, hxy, hpy⟩
  · rintro ⟨p, hBp, y, hxy, hpy⟩
    exact ⟨y, hxy, p, hBp, hpy⟩

/-- `May` is injective on relations. -/
theorem may_injective {r₁ r₂ : H → H → Prop} (h : May r₁ = May r₂) : r₁ = r₂ := by
  rw [← edge_may r₁, h, edge_may r₂]

/-- A transformer `T` is completely additive (preserves all unions, including empty)
if and only if there exists a unique relation `r : H → H → Prop` with `May r = T`. -/
theorem additive_iff_exists_unique_may (T : (H → Prop) → H → Prop) :
    Additive T ↔ ∃ r : H → H → Prop, May r = T ∧ ∀ r', May r' = T → r' = r := by
  constructor
  · intro h
    exact ⟨Edge T, may_edge h, fun _ hr' => may_injective (hr'.trans (may_edge h).symm)⟩
  · rintro ⟨r, rfl, _⟩
    exact additive_may r

/-- Existence form of the `May` characterization: `T` is completely additive iff
`T` is realized by `May r` for some relation `r : H → H → Prop`. -/
theorem additive_iff_exists_may (T : (H → Prop) → H → Prop) :
    Additive T ↔ ∃ r : H → H → Prop, May r = T :=
  ⟨fun h => ⟨Edge T, may_edge h⟩, fun ⟨r, hr⟩ => hr ▸ additive_may r⟩

/-! ## Characterization of `Force` (Monotonicity and Strictness) -/

/-- `May r` is monotone in its predicate argument. -/
theorem monotone_may (r : H → H → Prop) : Monotone (May r) :=
  fun _ _ hpq _ ⟨y, hxy, hpy⟩ => ⟨y, hxy, hpq y hpy⟩

/-- `May r` never accepts the empty predicate. -/
theorem strict_may (r : H → H → Prop) : Strict (May r) :=
  fun _ ⟨_, _, hfalse⟩ => hfalse

/-- `Must r` is monotone in its predicate argument. -/
theorem monotone_must (r : H → H → Prop) : Monotone (Must r) :=
  fun _ _ hpq _ ⟨hlive, hall⟩ => ⟨hlive, fun y hxy => hpq y (hall y hxy)⟩

/-- `Must r` never accepts the empty predicate, because `Live r x` yields an outcome. -/
theorem strict_must (r : H → H → Prop) : Strict (Must r) :=
  fun _ ⟨⟨y, hxy⟩, hall⟩ => hall y hxy

/-- `Force r` is monotone for any action family `r : M → H → H → Prop`
(over any index type `M : Type v`). -/
theorem monotone_force (r : M → H → H → Prop) : Monotone (Force r) :=
  fun _ _ hpq x ⟨m, hm⟩ => ⟨m, monotone_must (r m) hpq x hm⟩

/-- `Force r` never accepts the empty predicate for any action family
`r : M → H → H → Prop` (dead actions cannot witness `Force`). -/
theorem strict_force (r : M → H → H → Prop) : Strict (Force r) :=
  fun x ⟨m, hm⟩ => strict_must (r m) x hm

/-- Canonical action family associated to a predicate transformer `T`,
indexed by `M = (H → Prop) : Type u`: action `p` transitions from `x` to `y`
iff `T p x` holds and `p y` holds. -/
def ForceRel (T : (H → Prop) → H → Prop) : (H → Prop) → H → H → Prop :=
  fun p x y => T p x ∧ p y

/-- If `T` is monotone and strict, then the canonical action family `ForceRel T`
(with index type `H → Prop : Type u`) realizes `T` via `Force`. -/
theorem force_forceRel {T : (H → Prop) → H → Prop}
    (hmono : Monotone T) (hstrict : Strict T) :
    Force (ForceRel T) = T := by
  funext q x
  apply propext
  constructor
  · rintro ⟨p, ⟨_, hTpx, _⟩, hall⟩
    exact hmono (fun y hpy => hall y ⟨hTpx, hpy⟩) x hTpx
  · intro hTqx
    have hnonempty : ∃ y, q y :=
      Classical.byContradiction fun hno =>
        hstrict x (hmono (fun y hqy => hno ⟨y, hqy⟩) x hTqx)
    rcases hnonempty with ⟨y₀, hqy₀⟩
    exact ⟨q, ⟨y₀, hTqx, hqy₀⟩, fun _ h => h.2⟩

/-- A predicate transformer `T : (H → Prop) → H → Prop` is realizable as `Force r`
for some `M : Type u` and `r : M → H → H → Prop` if and only if `T` is monotone
with respect to predicate inclusion and rejects the empty predicate. -/
theorem monotone_strict_iff_exists_force (T : (H → Prop) → H → Prop) :
    (Monotone T ∧ Strict T) ↔ ∃ (M : Type u) (r : M → H → H → Prop), Force r = T := by
  constructor
  · rintro ⟨hmono, hstrict⟩
    exact ⟨H → Prop, ForceRel T, force_forceRel hmono hstrict⟩
  · rintro ⟨_, r, rfl⟩
    exact ⟨monotone_force r, strict_force r⟩

/-! ## When `Force r` Collapses to `May` -/

/-- `Edge (Force r) x y` holds iff some action `m` has `y` as its
sole outcome from `x`. -/
theorem edge_force_iff_sole (r : M → H → H → Prop) (x y : H) :
    Edge (Force r) x y ↔ ∃ m, ∀ z, r m x z ↔ z = y := by
  constructor
  · rintro ⟨m, ⟨z₀, hxz₀⟩, hall⟩
    have hxy : r m x y := hall z₀ hxz₀ ▸ hxz₀
    exact ⟨m, fun z => ⟨hall z, fun hzy => hzy ▸ hxy⟩⟩
  · rintro ⟨m, hsole⟩
    exact ⟨m, ⟨y, (hsole y).mpr rfl⟩, fun z hxz => (hsole z).mp hxz⟩

/-- The inclusion `May (Edge (Force r)) ≤ Force r` always holds for every action
family `r`: if `x` can force `{y}` individually and `p y` holds, then `x` can force `p`. -/
theorem may_edge_force_imp (r : M → H → H → Prop) (p : H → Prop) (x : H) :
    May (Edge (Force r)) p x → Force r p x := by
  rintro ⟨y, ⟨m, hlive, hall⟩, hpy⟩
  exact ⟨m, hlive, fun z hxz => hall z hxz ▸ hpy⟩

/-- `May (Edge (Force r)) = Force r` if and only if, at every origin `x : H`,
every live action `m : M` has an outcome `y` that can also be forced individually
by some live action `m' : M` whose outcomes from `x` are all equal to `y`. -/
theorem may_edge_force_eq_iff (r : M → H → H → Prop) :
    May (Edge (Force r)) = Force r ↔
      ∀ x m, Live (r m) x →
        ∃ y, r m x y ∧ ∃ m', Live (r m') x ∧ ∀ z, r m' x z → z = y := by
  constructor
  · intro heq x m hlive
    have hforce : Force r (r m x) x := ⟨m, hlive, fun _ h => h⟩
    have hmay : May (Edge (Force r)) (r m x) x := by
      rw [heq]
      exact hforce
    rcases hmay with ⟨y, hedge, hxy⟩
    exact ⟨y, hxy, hedge⟩
  · intro h
    funext p x
    apply propext
    constructor
    · exact may_edge_force_imp r p x
    · rintro ⟨m, hlive, hall⟩
      rcases h x m hlive with ⟨y, hxy, hedge⟩
      exact ⟨y, hedge, hall y hxy⟩

/-- Characterization of when a forcing transformer `Force r` equals `May s` for
some relation `s : H → H → Prop`: iff every live action at an origin `x` has an
outcome `y` that is also individually forceable by some live action `m'` whose
outcomes from `x` are all `y`. -/
theorem exists_may_eq_force_iff (r : M → H → H → Prop) :
    (∃ s : H → H → Prop, May s = Force r) ↔
      ∀ x m, Live (r m) x →
        ∃ y, r m x y ∧ ∃ m', Live (r m') x ∧ ∀ z, r m' x z → z = y := by
  rw [← may_edge_force_eq_iff r]
  constructor
  · rintro ⟨s, hs⟩
    rw [← hs, edge_may s]
  · intro h
    exact ⟨Edge (Force r), h⟩

/-- Equivalently, `Force r` is completely additive iff every live action at an
origin `x` has an individually forceable outcome. -/
theorem additive_force_iff (r : M → H → H → Prop) :
    Additive (Force r) ↔
      ∀ x m, Live (r m) x →
        ∃ y, r m x y ∧ ∃ m', Live (r m') x ∧ ∀ z, r m' x z → z = y :=
  (additive_iff_exists_may (Force r)).trans (exists_may_eq_force_iff r)

/-- Sufficient special case: if every action `r m` is deterministic (partial-functional)
from every origin `x`, then `Force r` equals `May` of the union relation
`fun x y => ∃ m, r m x y`. -/
theorem force_eq_may_of_deterministic (r : M → H → H → Prop)
    (hdet : ∀ x m y z, r m x y → r m x z → y = z) :
    May (fun x y => ∃ m, r m x y) = Force r := by
  have hedge : Edge (Force r) = fun x y => ∃ m, r m x y := by
    funext x y
    apply propext
    constructor
    · rintro ⟨m, ⟨z₀, hxz₀⟩, hall⟩
      exact ⟨m, hall z₀ hxz₀ ▸ hxz₀⟩
    · rintro ⟨m, hxy⟩
      exact ⟨m, ⟨y, hxy⟩, fun z hxz => hdet x m z y hxz hxy⟩
  rw [← hedge]
  exact (may_edge_force_eq_iff r).mpr fun x m ⟨y, hxy⟩ =>
    ⟨y, hxy, m, ⟨y, hxy⟩, fun z hxz => hdet x m z y hxz hxy⟩

end Intrinsic
