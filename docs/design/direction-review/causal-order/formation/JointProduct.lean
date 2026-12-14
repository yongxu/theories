import JointSupply

/-!
# JointProduct: When Marginal Per-Port Supplies Suffice Without Loss

This module characterizes exactly when replacing a joint supply over `I`-indexed ports by
independent per-port supplies loses no well-founded downstream feasibility. Three distinct
regimes must be kept separate:

1. **Pre-fixed product values** (`pins R x`, `KeepsInputs R R`, `Coherent R`): each port
   `i : I` is pinned to a fixed value `x i` ahead of time. `Coherent R` asserts that
   pointwise `Relabels R` upgrades to joint `KeepsInputs R R`.
2. **Re-selectable independent histories** (`Builds R t`, `MayUse`, `PreservesInputs R`,
   `supplyStep R`): each child tree `f i` contributes an offer `Builds R (f i)` whose
   value may be chosen independently when forming `.node a f`. `Coherent R` is sufficient
   for `PreservesInputs R` (`preservesInputs_of_coherent`, with no finiteness assumption on
   ports), not a necessary condition for bottom-up history updates.
3. **Arbitrary joint supplies from a single generation** (`MayFeed R X D`, `jointLower R X`,
   `marginal X`, `recombine X`): a correlated tuple `x : I → V` drawn from `X` is supplied
   simultaneously to all ports of a downstream diagram. Forgetting the joint correlation
   passes from `X` to `recombine X`, which is lossless across all well-founded diagrams iff
   every recombined tuple is covered in `jointLower R X` by a single `(y, B)` with `X y`
   and `Simulates R R B` (`forget_iff`, requiring no `Coherent R` assumption).

Main results:
- `coherent_iff_joint_product`: `Coherent R` holds iff `jointLower R` distributes over
  arbitrary Cartesian-product supplies `fun z => ∀ i, X i (z i)` as `∀ i, lower R (X i) (x i)`.
- `coherent_iff_image`: `Coherent R` holds iff closing port inputs by `lower R` before
  applying `Image R a` leaves the output `lower R` closure unchanged.
- `preservesInputs_of_coherent`: `Coherent R` implies `PreservesInputs R` (allowing
  arbitrary, possibly infinite, port types).
- `not_jointLower_witness`: assuming `CanProbe R I`, any tuple `z` not covered by a single
  `(y, B)` with `X y` and `Simulates R R B` has a concrete well-founded diagram `D`
  (`catalogue` of an origin certificate for `pins R z` via `CanProbe.certificate`) with
  `D.Feasible (pins R z)` and `¬ MayFeed R X D` (diagrams range over all their nodes,
  including parts not reachable from `D.root`).
- `forget_iff`: assuming `CanProbe R I`, replacing `X` by `recombine X` preserves `MayFeed`
  across all well-founded `NamedPorts P I` diagrams iff every recombined tuple `z` is
  jointly simulated into some `y ∈ X` by a single `Simulates R R B`. When `I` is empty and
  `R` has no successful zero-input step (even if zero-port constructors exist in `P` with
  no outputs), `Diagram.root` excludes empty diagrams so no well-founded downstream diagram
  is feasible at all, making the empty supply and the empty tuple indistinguishable.
- `forget_loss_witness` and `forget_fails_iff`: exact negative-witness forms (under
  `CanProbe R I`) isolating a concrete well-founded separating diagram whenever forgetting
  joint correlation loses precision.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

section

variable {S V : Type u} {P : S → Type u}

/-- `Coherent R` holds if and only if the joint downward closure `jointLower R` of every
Cartesian-product supply `fun z => ∀ i, X i (z i)` factors as the coordinatewise `lower R`
closures `∀ i, lower R (X i) (x i)`. -/
theorem coherent_iff_joint_product (R : Law P V) :
    Coherent R ↔
      ∀ (I : Type u) (X : I → V → Prop) (x : I → V),
        jointLower R (fun z => ∀ i, X i (z i)) x ↔ ∀ i, lower R (X i) (x i) := by
  constructor
  · intro hcoh I X x
    constructor
    · intro h i
      rcases (jointLower_iff R (fun z => ∀ j, X j (z j)) x).mp h with ⟨y, hy, B, hB, hxy⟩
      exact ⟨y i, hy i, (relabels_iff_simulates R (x i) (y i)).mpr ⟨B, hB, hxy i⟩⟩
    · intro h
      have h' : ∀ i, ∃ w, X i w ∧ Relabels R (x i) w := h
      rcases Classical.axiomOfChoice h' with ⟨y, hy⟩
      exact ⟨y, fun i => (hy i).1, hcoh I x y fun i => (hy i).2⟩
  · intro hprod I x y hxy
    have hlow : ∀ i, lower R (fun v => v = y i) (x i) :=
      fun i => ⟨y i, rfl, hxy i⟩
    rcases (hprod I (fun i v => v = y i) x).mpr hlow with ⟨z, hz, hxz⟩
    have hzy : z = y := funext hz
    rw [hzy] at hxz
    exact hxz

/-- `Coherent R` holds if and only if replacing each port input set `B i` by its `lower R`
closure before applying `Image R a` leaves `lower R (Image R a B)` unchanged. -/
theorem coherent_iff_image (R : Law P V) :
    Coherent R ↔
      ∀ (a : S) (B : P a → V → Prop),
        lower R (Image R a (fun i => lower R (B i))) = lower R (Image R a B) := by
  rw [coherent_iff]
  constructor
  · intro hsim a B
    funext v
    apply propext
    constructor
    · rintro ⟨w, ⟨f, hRf, hf⟩, hvw⟩
      have hf' : ∀ i, ∃ u, B i u ∧ Relabels R (f i) u := hf
      rcases Classical.axiomOfChoice hf' with ⟨g, hg⟩
      rcases hsim a f g w hRf (fun i => (hg i).2) with ⟨w', hRg, hww'⟩
      exact ⟨w', ⟨g, hRg, fun i => (hg i).1⟩, relabels_trans hvw hww'⟩
    · rintro ⟨w, ⟨f, hRf, hf⟩, hvw⟩
      exact ⟨w, ⟨f, hRf, fun i => ⟨f i, hf i, relabels_refl R (f i)⟩⟩, hvw⟩
  · intro himg a f g v hRf hfg
    let B : P a → V → Prop := fun i u => u = g i
    have hv : lower R (Image R a (fun i => lower R (B i))) v :=
      ⟨v, ⟨f, hRf, fun i => ⟨g i, rfl, hfg i⟩⟩, relabels_refl R v⟩
    rw [himg a B] at hv
    rcases hv with ⟨w, ⟨f', hRf', hf'⟩, hvw⟩
    have hEq : f' = g := funext fun i => hf' i
    rw [hEq] at hRf'
    exact ⟨w, hRf', hvw⟩

/-- `Coherent R` is sufficient for `PreservesInputs R`, with no finiteness restriction on
constructor port types `P a`. (It is not necessary in general for bottom-up history
updates, which operate on re-selectable independent child offers rather than arbitrary
pre-fixed product values.) -/
theorem preservesInputs_of_coherent (R : Law P V) (h : Coherent R) :
    PreservesInputs R := by
  have himg := (coherent_iff_image R).mp h
  intro a f g hfg
  refine (transferOn_iff_lower R (Builds R) (.node a f) (.node a g)).mpr ?_
  have hsub : ∀ i u, Builds R (f i) u → lower R (Builds R (g i)) u :=
    fun i u hu => (transferOn_iff_lower R (Builds R) (f i) (g i)).mp (hfg i) u
      ⟨u, hu, relabels_refl R u⟩
  intro v hv
  have hv' : lower R (Image R a (fun i => lower R (Builds R (g i)))) v := by
    rcases hv with ⟨w, hw, hvw⟩
    rcases (builds_node R a f w).mp hw with ⟨x, hRx, hx⟩
    exact ⟨w, ⟨x, hRx, fun i => hsub i (x i) (hx i)⟩, hvw⟩
  rw [himg a (fun i => Builds R (g i))] at hv'
  exact hv'

end

section

variable {S V I : Type u} {P : S → Type u}

/-- The marginal value set realized at port `i` by a joint supply `X`. -/
def marginal (X : (I → V) → Prop) (i : I) (v : V) : Prop :=
  ∃ x, X x ∧ x i = v

/-- Independent recombination of the per-port marginals of `X`, discarding cross-port
correlations from the originating generation. -/
def recombine (X : (I → V) → Prop) (z : I → V) : Prop :=
  ∀ i, marginal X i (z i)

/-- Every tuple in `X` belongs to the recombined product of its marginals. -/
theorem subset_recombine (X : (I → V) → Prop) {x : I → V} (hx : X x) :
    recombine X x :=
  fun _ => ⟨x, hx, rfl⟩

/-- General negative witness: assuming `CanProbe R I`, if a tuple `z : I → V` cannot be
covered in `X` by any single `(y, B)` with `X y` and `Simulates R R B`, then the
catalogue diagram of an origin certificate for `pins R z` (provided by `hp.certificate z`)
is a concrete well-founded diagram feasible under `pins R z` yet unfeedable by `X`. -/
theorem not_jointLower_witness (R : Law P V) (X : (I → V) → Prop) (hp : CanProbe R I)
    (z : I → V) (hno : ¬ ∃ y, X y ∧ ∃ B, Simulates R R B ∧ ∀ i, B (z i) (y i)) :
    ∃ (M : Type u) (D : Diagram (NamedPorts P I) M),
      WellFounded D.Earlier ∧ D.Feasible (pins R z) ∧ ¬ MayFeed R X D := by
  rcases hp.certificate z with ⟨o⟩
  refine ⟨Certificate (pins R z), catalogue o, catalogue_wf o, catalogue_feasible o, ?_⟩
  rintro ⟨y, hy, hcat⟩
  exact hno ⟨y, hy, (keepsInputs_iff R R z y).mp ((catalogue_iff o (pins R y)).mp hcat)⟩

/-- Exact criterion for lossless marginalization (requiring no `Coherent R` assumption):
assuming `CanProbe R I`, replacing a joint supply `X` by its independent marginal product
`recombine X` preserves downstream `MayFeed` across all well-founded `NamedPorts P I`
diagrams (whose runs cover all nodes, including non-root-reachable parts) if and only if
every recombined tuple `z` is jointly simulated into some `y ∈ X` by a single
`Simulates R R B`. When `I` is empty and `R` has no successful zero-input step (even if
portless constructors exist in `P` with no permitted output), `Diagram.root` excludes
empty diagrams so no well-founded diagram is feasible, collapsing empty `X` and its
recombined empty tuple. -/
theorem forget_iff (R : Law P V) (X : (I → V) → Prop) (hp : CanProbe R I) :
    (∀ (M : Type u) (D : Diagram (NamedPorts P I) M),
      WellFounded D.Earlier → (MayFeed R (recombine X) D ↔ MayFeed R X D)) ↔
      ∀ z, recombine X z → ∃ y, X y ∧ ∃ B, Simulates R R B ∧ ∀ i, B (z i) (y i) := by
  constructor
  · intro h z hz
    exact Classical.byContradiction fun hno => by
      rcases not_jointLower_witness R X hp z hno with ⟨M, D, hw, hfeas, hnotX⟩
      exact hnotX ((h M D hw).mp ⟨z, hz, hfeas⟩)
  · intro h M D hw
    refine ⟨(mayFeed_imp_iff R (recombine X) X hp).mpr
      (fun z hz => (jointLower_iff R X z).mpr (h z hz)) M D hw, ?_⟩
    rintro ⟨x, hx, hfeas⟩
    exact ⟨x, subset_recombine X hx, hfeas⟩

/-- Concrete negative witness for marginalization loss (assuming `CanProbe R I`): any
recombined tuple `z` lacking a single covering `(y, B)` with `X y` and `Simulates R R B`
admits a concrete well-founded diagram `D` that is feasible under `pins R z` (hence fed
by `recombine X`) yet not fed by `X`. -/
theorem forget_loss_witness (R : Law P V) (X : (I → V) → Prop) (hp : CanProbe R I)
    (z : I → V) (hz : recombine X z)
    (hno : ¬ ∃ y, X y ∧ ∃ B, Simulates R R B ∧ ∀ i, B (z i) (y i)) :
    ∃ (M : Type u) (D : Diagram (NamedPorts P I) M),
      WellFounded D.Earlier ∧ D.Feasible (pins R z) ∧
        MayFeed R (recombine X) D ∧ ¬ MayFeed R X D := by
  rcases not_jointLower_witness R X hp z hno with ⟨M, D, hw, hfeas, hnotX⟩
  exact ⟨M, D, hw, hfeas, ⟨z, hz, hfeas⟩, hnotX⟩

/-- Exact failure equivalence for marginalization (assuming `CanProbe R I`): some
well-founded downstream diagram is fed by `recombine X` but not by `X` if and only if
some recombined tuple `z` lacks a single covering `(y, B)` with `X y` and
`Simulates R R B`. -/
theorem forget_fails_iff (R : Law P V) (X : (I → V) → Prop) (hp : CanProbe R I) :
    (∃ (M : Type u) (D : Diagram (NamedPorts P I) M),
      WellFounded D.Earlier ∧ MayFeed R (recombine X) D ∧ ¬ MayFeed R X D) ↔
      ∃ z, recombine X z ∧ ¬ ∃ y, X y ∧ ∃ B, Simulates R R B ∧ ∀ i, B (z i) (y i) := by
  constructor
  · rintro ⟨M, D, hw, hrec, hnotX⟩
    exact Classical.byContradiction fun hno =>
      hnotX (((forget_iff R X hp).mpr (fun z hz =>
        Classical.byContradiction fun hnz => hno ⟨z, hz, hnz⟩) M D hw).mp hrec)
  · rintro ⟨z, hz, hno⟩
    rcases forget_loss_witness R X hp z hz hno with ⟨M, D, hw, _, hrec, hnotX⟩
    exact ⟨M, D, hw, hrec, hnotX⟩

end

end Intrinsic.Formation
