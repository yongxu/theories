import JointSimulation

/-!
# JointSupply: Joint Input Records and Compositional Routing

When multiple upstream ports supply mutually constrained values `x : I → V` from a
supply set `X : (I → V) → Prop`, a downstream well-founded diagram `D` over
`NamedPorts P I` can proceed (`MayFeed R X D`) whenever some `x` in `X` makes `D`
feasible under `pins R x`. Here `D.Feasible` quantifies over all nodes `N` of `D`,
including parts not reachable from `D.root` (no single-root restriction), while the
designated `D.root : N` excludes empty diagrams.

- `CanProbe R I` holds when either `I` is nonempty or `R` admits some successful
  zero-input step (`∃ a (h : P a → False) v, R a (fun i => False.elim (h i)) v`).
  `CanProbe.certificate` builds an origin certificate for `pins R x`, while
  `canProbe_of_feasible` shows that any feasible well-founded downstream diagram forces
  `CanProbe R I`.
- The downward closure `jointLower R X` under `KeepsInputs R R` (characterized locally
  by `Simulates R R` via `jointLower_iff`) is the exact invariant of `X` preserved
  across all well-founded downstream diagrams whenever `CanProbe R I` holds
  (`mayFeed_imp_iff`, `mayFeed_iff_subset`, `jointLower_eq_iff`). Moreover,
  `canProbe_iff_exact` shows that `CanProbe R I` is not only sufficient but necessary
  for this exactness: when `I` is empty and `R` has no successful zero-input step
  (including when zero-port constructors exist in `P` yet produce no outputs under `R`),
  because `Diagram.root` excludes empty diagrams, no well-founded downstream diagram is
  feasible at all, so downstream feeding cannot distinguish the empty supply from the
  empty tuple.
- Given a well-founded diagram `D` with output taps `out : J → N`, `D.route out R X`
  collects the correlated tuples produced in a single run of `D` (allowing repeated
  taps and arbitrary non-root-reachable diagram nodes). Passing from `X` to
  `jointLower R X` preserves the induced joint record on the outputs
  (`Diagram.route_keeps`, `Diagram.route_exact`), unconditionally without `CanProbe`
  and with no inhabitedness, finiteness, totality, rootedness, or determinism
  assumptions. Note that while `Diagram.route_exact` never needs `CanProbe`, without
  `CanProbe R J` on the output side its `jointLower` output record cannot be called
  the coarsest downstream-feeding invariant, since no downstream probe over
  `NamedPorts P J` can then distinguish an empty supply from the empty tuple.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S V I J N : Type u} {P : S → Type u}

/-- Supply set `X` can feed diagram `D` under `R` when some joint assignment `x` in `X`
makes `D` feasible under `pins R x`. -/
def MayFeed (R : Law P V) (X : (I → V) → Prop) (D : Diagram (NamedPorts P I) N) : Prop :=
  ∃ x, X x ∧ D.Feasible (pins R x)

/-- Downward closure of a joint supply `X` under `KeepsInputs R R`: tuples `x` whose
well-founded downstream feasibility is covered by some tuple `y` in `X`. -/
def jointLower (R : Law P V) (X : (I → V) → Prop) (x : I → V) : Prop :=
  ∃ y, X y ∧ KeepsInputs R R x y

/-- Local forward-simulation characterization of `jointLower`. -/
theorem jointLower_iff (R : Law P V) (X : (I → V) → Prop) (x : I → V) :
    jointLower R X x ↔ ∃ y, X y ∧ ∃ B, Simulates R R B ∧ ∀ i, B (x i) (y i) := by
  constructor
  · rintro ⟨y, hy, hkeep⟩
    exact ⟨y, hy, (keepsInputs_iff R R x y).mp hkeep⟩
  · rintro ⟨y, hy, hsim⟩
    exact ⟨y, hy, (keepsInputs_iff R R x y).mpr hsim⟩

/-- A downstream diagram over `NamedPorts P I` can probe a supply under `R` when either
at least one named input port exists (`Nonempty I`) or `R` itself has a successful
zero-input step (not merely a portless constructor with no permitted output). -/
def CanProbe (R : Law P V) (I : Type u) : Prop :=
  Nonempty I ∨ ∃ (a : S) (h : P a → False) (v : V), R a (fun i => False.elim (h i)) v

/-- Any probing witness `CanProbe R I` yields a realization certificate for `pins R x`,
either at a pinned input `Sum.inl i` or at a natively realizable zero-input step
`Sum.inr a`. -/
theorem CanProbe.certificate {R : Law P V} (hp : CanProbe R I) (x : I → V) :
    Nonempty (Certificate (pins R x)) := by
  cases hp with
  | inl hi =>
    rcases hi with ⟨i⟩
    exact ⟨originCert (R := pins R x) (a := Sum.inl i) PEmpty.elim (x := x i) rfl⟩
  | inr h0 =>
    rcases h0 with ⟨a, ha, v, hv⟩
    exact ⟨originCert (R := pins R x) (a := Sum.inr a) ha (x := v) hv⟩

/-- Any feasible well-founded diagram over `NamedPorts P I` witnesses `CanProbe R I`:
descending from `D.root` along `D.Earlier` must reach a portless node, which is either
a named input or a successful zero-input step of `R`. -/
theorem canProbe_of_feasible {R : Law P V} {x : I → V} {D : Diagram (NamedPorts P I) N}
    (hw : WellFounded D.Earlier) (h : D.Feasible (pins R x)) : CanProbe R I := by
  rcases h with ⟨f, hf⟩
  have step : ∀ (a : Sum I S) (g : NamedPorts P I a → V) (v : V),
      (NamedPorts P I a → False) → pins R x a g v → CanProbe R I := by
    intro a g v ha hpin
    cases a with
    | inl i => exact Or.inl ⟨i⟩
    | inr a =>
      have ha' : P a → False := ha
      have hg : (g : P a → V) = fun i => False.elim (ha' i) :=
        funext fun i => False.elim (ha' i)
      change R a g v at hpin
      rw [hg] at hpin
      exact Or.inr ⟨a, ha', v, hpin⟩
  refine hw.induction (C := fun _ => CanProbe R I) D.root ?_
  intro n ih
  cases Classical.em (Nonempty (NamedPorts P I (D.op n))) with
  | inl hne =>
    rcases hne with ⟨j⟩
    exact ih (D.src n j) ⟨j, rfl⟩
  | inr hne =>
    exact step (D.op n) (fun i => f (D.src n i)) (f n) (fun j => hne ⟨j⟩) (hf n)

/-- Downstream feeding inclusion is equivalent to membership in `jointLower R Y`
whenever `CanProbe R I` holds. When `I` is empty and `R` has no successful zero-input
step (even if portless constructors exist in `P` with no outputs), `Diagram.root`
excludes empty diagrams so no well-founded downstream diagram is feasible, collapsing
the distinction between an empty supply and the empty tuple. -/
theorem mayFeed_imp_iff (R : Law P V) (X Y : (I → V) → Prop) (hp : CanProbe R I) :
    (∀ (M : Type u) (D : Diagram (NamedPorts P I) M),
      WellFounded D.Earlier → MayFeed R X D → MayFeed R Y D) ↔
      ∀ x, X x → jointLower R Y x := by
  constructor
  · intro h x hx
    rcases hp.certificate x with ⟨o⟩
    rcases h (Certificate (pins R x)) (catalogue o) (catalogue_wf o)
        ⟨x, hx, catalogue_feasible o⟩ with ⟨y, hy, hcat⟩
    exact ⟨y, hy, (catalogue_iff o (pins R y)).mp hcat⟩
  · intro h M D hw ⟨x, hx, hfeas⟩
    rcases h x hx with ⟨y, hy, hkeep⟩
    exact ⟨y, hy, hkeep M D hw hfeas⟩

/-- Downstream feeding inclusion is equivalent to inclusion of `jointLower` closures
whenever `CanProbe R I` holds. -/
theorem mayFeed_iff_subset (R : Law P V) (X Y : (I → V) → Prop) (hp : CanProbe R I) :
    (∀ (M : Type u) (D : Diagram (NamedPorts P I) M),
      WellFounded D.Earlier → MayFeed R X D → MayFeed R Y D) ↔
      ∀ x, jointLower R X x → jointLower R Y x := by
  rw [mayFeed_imp_iff R X Y hp]
  constructor
  · intro h x ⟨y, hy, hxy⟩
    rcases h y hy with ⟨z, hz, hyz⟩
    exact ⟨z, hz, fun M D hw hf => hyz M D hw (hxy M D hw hf)⟩
  · intro h x hx
    exact h x ⟨x, hx, fun _ _ _ hf => hf⟩

/-- Two joint supplies feed the exact same well-founded downstream diagrams if and only
if they have the same `jointLower` closure (assuming `CanProbe R I`). -/
theorem jointLower_eq_iff (R : Law P V) (X Y : (I → V) → Prop) (hp : CanProbe R I) :
    jointLower R X = jointLower R Y ↔
      ∀ (M : Type u) (D : Diagram (NamedPorts P I) M),
        WellFounded D.Earlier → (MayFeed R X D ↔ MayFeed R Y D) := by
  constructor
  · intro heq M D hw
    have hxy : ∀ x, jointLower R X x → jointLower R Y x := fun x hx => by
      rw [← heq]
      exact hx
    have hyx : ∀ x, jointLower R Y x → jointLower R X x := fun x hx => by
      rw [heq]
      exact hx
    exact ⟨(mayFeed_iff_subset R X Y hp).mpr hxy M D hw,
      (mayFeed_iff_subset R Y X hp).mpr hyx M D hw⟩
  · intro hiff
    have hxy : ∀ x, jointLower R X x → jointLower R Y x :=
      (mayFeed_iff_subset R X Y hp).mp fun M D hw h => (hiff M D hw).mp h
    have hyx : ∀ x, jointLower R Y x → jointLower R X x :=
      (mayFeed_iff_subset R Y X hp).mp fun M D hw h => (hiff M D hw).mpr h
    funext x
    exact propext ⟨hxy x, hyx x⟩

/-- Exact boundary of `jointLower` completeness: equality of `jointLower` closures
coincides with downstream `MayFeed` equivalence across all well-founded diagrams (for
every pair of supplies `X, Y`) if and only if `CanProbe R I` holds. When `¬ CanProbe R I`,
`I` is empty and no well-founded diagram is feasible (since `Diagram.root` excludes empty
diagrams), so `MayFeed` cannot separate the singleton empty tuple from the empty supply. -/
theorem canProbe_iff_exact (R : Law P V) (I : Type u) :
    CanProbe R I ↔
      ∀ (X Y : (I → V) → Prop),
        (jointLower R X = jointLower R Y ↔
          ∀ (M : Type u) (D : Diagram (NamedPorts P I) M),
            WellFounded D.Earlier → (MayFeed R X D ↔ MayFeed R Y D)) := by
  constructor
  · intro hp X Y
    exact jointLower_eq_iff R X Y hp
  · intro hall
    refine Classical.byContradiction fun hn => ?_
    have hiff : ∀ (M : Type u) (D : Diagram (NamedPorts P I) M),
        WellFounded D.Earlier →
          (MayFeed R (fun _ => True) D ↔ MayFeed R (fun _ => False) D) := by
      intro M D hw
      constructor
      · rintro ⟨x, _, hfeas⟩
        exact False.elim (hn (canProbe_of_feasible hw hfeas))
      · rintro ⟨_, hF, _⟩
        exact False.elim hF
    have heq : jointLower R (fun _ => True) = jointLower R (fun _ => False) :=
      (hall (fun _ => True) (fun _ => False)).mpr hiff
    let x : I → V := fun i => False.elim (hn (Or.inl ⟨i⟩))
    have hx : jointLower R (fun _ => True) x := ⟨x, trivial, fun _ _ _ h => h⟩
    rw [heq] at hx
    rcases hx with ⟨_, hF, _⟩
    exact hF

/-- Correlated output tuples realized along `out` in a single run of `D` fed by `X`.
Repeated output taps are permitted and retain their shared-run correlation; runs cover
all nodes of `D`, including parts not reachable from `D.root`. -/
def Diagram.route (D : Diagram (NamedPorts P I) N) (out : J → N) (R : Law P V)
    (X : (I → V) → Prop) (z : J → V) : Prop :=
  ∃ x, X x ∧ ∃ f, D.Runs (pins R x) f ∧ ∀ j, z j = f (out j)

/-- A `KeepsInputs` relation on upstream inputs lifts through any well-founded diagram
to a `KeepsInputs` relation on the correlated output tuple tapped by `out`. -/
theorem Diagram.route_keeps (D : Diagram (NamedPorts P I) N) (out : J → N)
    (hw : WellFounded D.Earlier) (R : Law P V) {x y : I → V} (h : KeepsInputs R R x y)
    {f : N → V} (hf : D.Runs (pins R x) f) :
    ∃ g, D.Runs (pins R y) g ∧ KeepsInputs R R (fun j => f (out j)) (fun j => g (out j)) := by
  rcases (keepsInputs_iff R R x y).mp h with ⟨B, hB, hxy⟩
  rcases (hB.pins hxy).lift_run D hw hf with ⟨g, hg, hfg⟩
  exact ⟨g, hg, (keepsInputs_iff R R (fun j => f (out j)) (fun j => g (out j))).mpr
    ⟨B, hB, fun j => hfg (out j)⟩⟩

/-- Compositionality of joint records: closing the upstream supply under `jointLower`
before routing through a well-founded diagram `D` yields the exact same output
`jointLower` closure as routing the raw supply directly. This holds unconditionally
without `CanProbe`; however, if `¬ CanProbe R J`, the output `jointLower` closure is
strictly finer than downstream `MayFeed` equivalence over `NamedPorts P J` and cannot
be called the coarsest output invariant. -/
theorem Diagram.route_exact (D : Diagram (NamedPorts P I) N) (out : J → N)
    (hw : WellFounded D.Earlier) (R : Law P V) (X : (I → V) → Prop) :
    jointLower R (D.route out R (jointLower R X)) = jointLower R (D.route out R X) := by
  funext z
  apply propext
  constructor
  · rintro ⟨z₁, ⟨x, ⟨y, hy, hxy⟩, f, hf, hfz₁⟩, hzz₁⟩
    rcases D.route_keeps out hw R hxy hf with ⟨g, hg, hfg⟩
    have hzeq : z₁ = fun j => f (out j) := funext hfz₁
    rw [hzeq] at hzz₁
    exact ⟨fun j => g (out j), ⟨y, hy, g, hg, fun _ => rfl⟩,
      fun M E hwE hfeas => hfg M E hwE (hzz₁ M E hwE hfeas)⟩
  · rintro ⟨z₁, ⟨x, hx, f, hf, hfz₁⟩, hzz₁⟩
    exact ⟨z₁, ⟨x, ⟨x, hx, fun _ _ _ h => h⟩, f, hf, hfz₁⟩, hzz₁⟩

end Intrinsic.Formation
