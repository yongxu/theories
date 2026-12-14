import Network

/-!
# OpenInputs: Open-Source Diagrams, Substitution Boundaries, and Total/Determinate Criteria

This module extends a fixed formation law `R : Law P V` to diagrams with open
source inputs (`OpenPorts P`), where every `none` node represents the same
injected source value while every `some a` node behaves as constructor `a` under
`R`. No root-reachability (`Rooted`), finiteness, decidability, or preset readout
is assumed: diagrams may branch, share, reconverge, and carry multiple endpoints.

- `pin R v` pins every `none` node to a single source value `v`, leaving all
  `some a` nodes governed by `R`.
- `MayUse R X D` asks whether *some* `v` in `X` admits a feasible run of `D`
  under `pin R v`; `EachUse R X D` asks whether *every* `v` in `X` admits a
  feasible run (with downstream runs allowed to depend on `v`; vacuously true
  when `X` is empty, hence not a worst-case whole-diagram safety claim).
- `parallelLaw` and `Diagram.feasible_parallelLaw` show that realizing an indexed
  family of laws on a shared diagram is equivalent to realizing each component
  independently.
- `Total R` yields unconditional feasibility on any well-founded diagram
  (`Diagram.feasible_of_total`) and unconditional tree possibility
  (`possible_of_total`), collapsing `MayUse` to non-emptiness of `X` and making
  `EachUse` unconditionally true: bare feasibility cannot separate formation
  histories under a total law.
- Under `Determinate R`, pinning preserves determinacy (`pin_determinate`),
  feasibility on any unfolding diagram (without `Rooted`) is equivalent to
  pointwise possibility at every node (`feasible_iff_all_possible`), and for any
  possible tree `t`, `MayUse R (Builds R t) D` and `EachUse R (Builds R t) D`
  collapse to the single value built by `t`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

/-- Extend constructor ports `P` with an open input constructor `none` carrying
no input ports (`PEmpty.{u+1}` in `Type u`). -/
def OpenPorts {S : Type u} (P : S → Type u) : Option S → Type u
  | none => PEmpty.{u+1}
  | some a => P a

variable {S : Type u} {P : S → Type u} {V N I : Type u}

/-- Pin every `none` node of an open diagram to the same source value `v`, while
retaining the ambient law `R` at all `some a` nodes. -/
def pin (R : Law P V) (v : V) : Law (OpenPorts P) V
  | none, _, x => x = v
  | some a, g, x => R a g x

/-- Some value `v` in `X` makes the open diagram `D` feasible under `pin R v`. -/
def MayUse (R : Law P V) (X : V → Prop) (D : Diagram (OpenPorts P) N) : Prop :=
  ∃ v, X v ∧ D.Feasible (pin R v)

/-- Every value `v` in `X` admits a feasible run of `D` under `pin R v`
(downstream node assignments may vary with `v`; vacuously true if `X` is empty). -/
def EachUse (R : Law P V) (X : V → Prop) (D : Diagram (OpenPorts P) N) : Prop :=
  ∀ v, X v → D.Feasible (pin R v)

/-- When `X` is inhabited, universal feasibility `EachUse` implies existential
feasibility `MayUse`. -/
theorem mayUse_of_eachUse {R : Law P V} {X : V → Prop} {D : Diagram (OpenPorts P) N}
    (hne : ∃ v, X v) (h : EachUse R X D) : MayUse R X D :=
  let ⟨v, hv⟩ := hne
  ⟨v, hv, h v hv⟩

/-- Pointwise parallel product of an `I`-indexed family of formation laws on the
same constructor signature `P`. -/
def parallelLaw (R : I → Law P V) : Law P (I → V) :=
  fun a f v => ∀ i, R i a (fun k => f k i) (v i)

/-- A diagram is feasible under `parallelLaw R` if and only if it is feasible
under each component law `R i`. -/
theorem Diagram.feasible_parallelLaw (D : Diagram P N) (R : I → Law P V) :
    D.Feasible (parallelLaw R) ↔ ∀ i, D.Feasible (R i) := by
  constructor
  · intro ⟨v, hv⟩ i
    exact ⟨fun n => v n i, fun n => hv n i⟩
  · intro h
    have h' : ∀ i, ∃ v : N → V, D.Runs (R i) v := h
    have ⟨f, hf⟩ := Classical.axiomOfChoice h'
    exact ⟨fun n i => f i n, fun n i => hf i n⟩

/-- A formation law is total when every constructor and tuple of input values
permits at least one output value. -/
def Total (R : Law P V) : Prop := ∀ a f, ∃ v, R a f v

/-- Every well-founded diagram is feasible under any total formation law
(no `Rooted` or `NoSharing` assumption is required). -/
theorem Diagram.feasible_of_total (D : Diagram P N) (hw : WellFounded D.Earlier)
    {R : Law P V} (ht : Total R) : D.Feasible R := by
  let step : ∀ n, (∀ m, D.Earlier m n → V) → V :=
    fun n rec => Classical.choose (ht (D.op n) (fun i => rec (D.src n i) ⟨i, rfl⟩))
  refine ⟨hw.fix step, fun n => ?_⟩
  rw [WellFounded.fix_eq hw step n]
  exact Classical.choose_spec (ht (D.op n) (fun i => hw.fix step (D.src n i)))

/-- Pinning an open input to `v` preserves totality. -/
theorem pin_total {R : Law P V} (ht : Total R) (v : V) : Total (pin R v) := by
  intro a g
  cases a with
  | none => exact ⟨v, rfl⟩
  | some a => exact ht a g

/-- Under a total law, `MayUse R X D` on a well-founded open diagram holds if
and only if `X` is non-empty. -/
theorem mayUse_iff_of_total (D : Diagram (OpenPorts P) N) (hw : WellFounded D.Earlier)
    {R : Law P V} (ht : Total R) (X : V → Prop) :
    MayUse R X D ↔ ∃ v, X v := by
  constructor
  · intro ⟨v, hv, _⟩
    exact ⟨v, hv⟩
  · intro ⟨v, hv⟩
    exact ⟨v, hv, D.feasible_of_total hw (pin_total ht v)⟩

/-- Under a total law, `EachUse R X D` holds unconditionally on every
well-founded open diagram. -/
theorem eachUse_of_total (D : Diagram (OpenPorts P) N) (hw : WellFounded D.Earlier)
    {R : Law P V} (ht : Total R) (X : V → Prop) :
    EachUse R X D :=
  fun v _ => D.feasible_of_total hw (pin_total ht v)

/-- Under a total law, every formation tree is possible. -/
theorem possible_of_total {R : Law P V} (ht : Total R) (t : Tree P) : Possible R t := by
  induction t with
  | node a f ih =>
    let g : P a → V := fun i => Classical.choose (ih i)
    have ⟨v, hv⟩ := ht a g
    exact ⟨v, (builds_node R a f v).mpr ⟨g, hv, fun i => Classical.choose_spec (ih i)⟩⟩

/-- Consequently, under a total law every history `t` satisfies `MayUse` (as well
as `EachUse`) on every well-founded open diagram: feasibility alone cannot
distinguish formation histories. -/
theorem mayUse_builds_of_total (D : Diagram (OpenPorts P) N) (hw : WellFounded D.Earlier)
    {R : Law P V} (ht : Total R) (t : Tree P) :
    MayUse R (Builds R t) D :=
  (mayUse_iff_of_total D hw ht (Builds R t)).mpr (possible_of_total ht t)

/-- Pinning an open input to `v` preserves determinacy. -/
theorem pin_determinate {R : Law P V} (hd : Determinate R) (v : V) : Determinate (pin R v) := by
  intro a g x y hx hy
  cases a with
  | none =>
    change x = v at hx
    change y = v at hy
    exact hx.trans hy.symm
  | some a =>
    change R a g x at hx
    change R a g y at hy
    exact hd hx hy

/-- Under a determinate law on an unfolding diagram (without `Rooted`), diagram
feasibility is equivalent to pointwise possibility of every node's unfolding. -/
theorem feasible_iff_all_possible (D : Diagram P N) {t : N → Tree P} (ht : D.Unfolds t)
    {R : Law P V} (hd : Determinate R) : D.Feasible R ↔ ∀ n, Possible R (t n) := by
  constructor
  · intro ⟨v, hv⟩ n
    exact ⟨v n, D.runs_builds ht hv n⟩
  · intro hpos
    let v : N → V := fun n => Classical.choose (hpos n)
    have hv : ∀ n, Builds R (t n) (v n) := fun n => Classical.choose_spec (hpos n)
    refine ⟨v, fun n => ?_⟩
    have hbn : Builds R (t n) (v n) := hv n
    rw [ht n, builds_node] at hbn
    have ⟨g, hRg, hgkids⟩ := hbn
    have hg : g = fun i => v (D.src n i) :=
      funext fun i => builds_unique hd (hgkids i) (hv (D.src n i))
    rw [hg] at hRg
    exact hRg

/-- Under a determinate law, if `t` builds `v`, `MayUse R (Builds R t) D` reduces
to feasibility of `D` pinned at that unique `v`. -/
theorem mayUse_builds_iff_of_determinate {R : Law P V} (hd : Determinate R)
    {t : Tree P} {v : V} (hv : Builds R t v) (D : Diagram (OpenPorts P) N) :
    MayUse R (Builds R t) D ↔ D.Feasible (pin R v) := by
  constructor
  · intro ⟨w, hw, hfeas⟩
    rw [builds_unique hd hw hv] at hfeas
    exact hfeas
  · intro hfeas
    exact ⟨v, hv, hfeas⟩

/-- Under a determinate law, if `t` builds `v`, `EachUse R (Builds R t) D`
reduces to feasibility of `D` pinned at that unique `v`. -/
theorem eachUse_builds_iff_of_determinate {R : Law P V} (hd : Determinate R)
    {t : Tree P} {v : V} (hv : Builds R t v) (D : Diagram (OpenPorts P) N) :
    EachUse R (Builds R t) D ↔ D.Feasible (pin R v) := by
  constructor
  · intro h
    exact h v hv
  · intro hfeas w hw
    rw [builds_unique hd hw hv]
    exact hfeas

/-- Under a determinate law and a possible history `t`, existential and universal
open-input feasibility coincide. (When `¬ Possible R t`, `MayUse` is false while
`EachUse` is vacuously true.) -/
theorem mayUse_iff_eachUse_of_determinate {R : Law P V} (hd : Determinate R)
    {t : Tree P} (hp : Possible R t) (D : Diagram (OpenPorts P) N) :
    MayUse R (Builds R t) D ↔ EachUse R (Builds R t) D :=
  let ⟨_, hv⟩ := hp
  (mayUse_builds_iff_of_determinate hd hv D).trans
    (eachUse_builds_iff_of_determinate hd hv D).symm

/-- Pointwise unfolding criterion for `MayUse` under a determinate law. -/
theorem mayUse_iff_all_possible (D : Diagram (OpenPorts P) N)
    {u : N → Tree (OpenPorts P)} (hu : D.Unfolds u)
    {R : Law P V} (hd : Determinate R) (X : V → Prop) :
    MayUse R X D ↔ ∃ v, X v ∧ ∀ n, Possible (pin R v) (u n) := by
  constructor
  · intro ⟨v, hv, hfeas⟩
    exact ⟨v, hv, (feasible_iff_all_possible D hu (pin_determinate hd v)).mp hfeas⟩
  · intro ⟨v, hv, hall⟩
    exact ⟨v, hv, (feasible_iff_all_possible D hu (pin_determinate hd v)).mpr hall⟩

/-- Pointwise unfolding criterion for `EachUse` under a determinate law. -/
theorem eachUse_iff_all_possible (D : Diagram (OpenPorts P) N)
    {u : N → Tree (OpenPorts P)} (hu : D.Unfolds u)
    {R : Law P V} (hd : Determinate R) (X : V → Prop) :
    EachUse R X D ↔ ∀ v, X v → ∀ n, Possible (pin R v) (u n) := by
  constructor
  · intro h v hv
    exact (feasible_iff_all_possible D hu (pin_determinate hd v)).mp (h v hv)
  · intro h v hv
    exact (feasible_iff_all_possible D hu (pin_determinate hd v)).mpr (h v hv)

/-- Combined unfolding criterion for a determinate law and a history `t` building
`v`: `MayUse R (Builds R t) D` holds iff every node of `D`'s unfolding is
possible under `pin R v`. -/
theorem mayUse_builds_iff_all_possible (D : Diagram (OpenPorts P) N)
    {u : N → Tree (OpenPorts P)} (hu : D.Unfolds u)
    {R : Law P V} (hd : Determinate R) {t : Tree P} {v : V} (hv : Builds R t v) :
    MayUse R (Builds R t) D ↔ ∀ n, Possible (pin R v) (u n) :=
  (mayUse_builds_iff_of_determinate hd hv D).trans
    (feasible_iff_all_possible D hu (pin_determinate hd v))

end Intrinsic.Formation
