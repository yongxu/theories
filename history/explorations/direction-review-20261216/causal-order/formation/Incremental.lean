import Retention
import After
import HeightBound
import SupplyUpdate

/-!
# Incremental: Local Updatability Boundaries for Coarsest Sufficient History Records

This module characterizes when the coarsest sufficient history record `TransferOn R (Builds R)`
can be updated locally bottom-up, when finite representability or uniform finite testability
yields a finite-state local fold `FiniteMemory R`, and the corresponding universal signature
boundaries across all local laws `R : Law P V`:

1. Finite-difference child congruence (`transferOn_node_of_diff_list`, `preservesInputs_of_ports`).
2. Transfer-row equality and local updatability (`row_eq_iff`, `rows_update`).
3. Finite-state local folds vs. `Represented` and `UniformTests` (`FiniteMemory`,
   `represented_of_finiteMemory`, `finiteMemory_iff`, `finiteMemory_iff_uniform`).
4. Three universal signature-level criteria (`universal_rows_iff`, `universal_supply_iff`,
   `universal_finiteMemory_iff`), preserving empty-signature and empty-tree cases.

Scope note: Section 4 states **universal signature-level bounds** over all same-universe local
laws `R : Law P V`. It does not claim that every law on an infinite-port signature fails, nor
that the three properties are unconditionally equivalent on a single fixed law `R`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u v

/-! ## 1. Finite-Difference Congruence and `PreservesInputs` -/

section

variable {S V : Type u} {P : S → Type u}

/-- Simultaneous child replacement along a finite port list covering all differing ports
preserves `TransferOn R (Builds R)` for any local relational law `R`. -/
theorem transferOn_node_of_diff_list {R : Law P V} {a : S} {f g : P a → Tree P}
    (l : List (P a)) (hd : ∀ i, i ∉ l → f i = g i)
    (hfg : ∀ i, i ∈ l → TransferOn R (Builds R) (f i) (g i)) :
    TransferOn R (Builds R) (.node a f) (.node a g) :=
  node_of_diff_list (transferOn_refl R (Builds R))
    (fun _ _ _ hxy hyz => transferOn_trans hxy hyz)
    (fun _ _ h => transferOn_put h) l hd hfg

/-- Whenever nonemptiness of `Tree P` yields finite ports, every local relational law `R`
satisfies input-replacement congruence `PreservesInputs R`. -/
theorem preservesInputs_of_ports (R : Law P V) (hp : Nonempty (Tree P) → FinitePorts P) :
    PreservesInputs R := by
  intro a f g hfg
  rcases hp ⟨Tree.node a f⟩ a with ⟨l, hl⟩
  exact transferOn_node_of_diff_list l (fun i hi => False.elim (hi (hl i))) (fun i _ => hfg i)

/-! ## 2. Row Equality and Local Updatability of Transfer Rows -/

/-- Two histories share the same coarsest transfer row `TransferOn R (Builds R)` if and
only if they are mutually `TransferOn`-replaceable. -/
theorem row_eq_iff (R : Law P V) (x y : Tree P) :
    TransferOn R (Builds R) x = TransferOn R (Builds R) y ↔
      TransferOn R (Builds R) x y ∧ TransferOn R (Builds R) y x := by
  constructor
  · intro h
    exact ⟨Eq.mpr (congrFun h y) (transferOn_refl R (Builds R) y),
      Eq.mp (congrFun h x) (transferOn_refl R (Builds R) x)⟩
  · rintro ⟨hxy, hyx⟩
    funext z
    exact propext ⟨fun hxz => transferOn_trans hyx hxz, fun hyz => transferOn_trans hxy hyz⟩

/-- Input-replacement congruence `PreservesInputs R` implies that the coarsest sufficient
record `TransferOn R (Builds R)` is locally updatable by a bottom-up fold. -/
theorem rows_update {R : Law P V} (h : PreservesInputs R) :
    Updates (TransferOn R (Builds R)) := by
  refine (updates_iff (TransferOn R (Builds R))).mpr fun a f g he => ?_
  refine (row_eq_iff R (.node a f) (.node a g)).mpr ⟨?_, ?_⟩
  · exact h a f g fun i => ((row_eq_iff R (f i) (g i)).mp (he i)).1
  · exact h a g f fun i => ((row_eq_iff R (f i) (g i)).mp (he i)).2

/-! ## 3. Finite-State Local Memory vs. Representability and Uniform Tests -/

/-- Existence of a finitely covered state space `Q : Type u` and local transition `step`
whose bottom-up fold determines mutual interchangeability across all well-founded shared
open-input diagrams (by symmetry of equality, covering failed trees as well). This is a
purely structural fold condition; it asserts neither computability nor a learning agent. -/
def FiniteMemory (R : Law P V) : Prop :=
  ∃ (Q : Type u) (step : ∀ a : S, (P a → Q) → Q), Covered (fun _ : Q => True) ∧
    ∀ x y, foldTree step x = foldTree step y → TransferOn R (Builds R) x y

/-- Any finite-state local fold refining `TransferOn R (Builds R)` forces finite
representability `Represented R (Builds R)`. -/
theorem represented_of_finiteMemory {R : Law P V} (hf : FiniteMemory R) :
    Represented R (Builds R) := by
  rcases hf with ⟨Q, step, hcov, htr⟩
  rcases (preorder_record_iff (TransferOn R (Builds R))
      (transferOn_refl R (Builds R))
      (fun _ _ _ hxy hyz => transferOn_trans hxy hyz)
      (foldTree step)).mp htr with ⟨d, hd⟩
  refine (represented_iff_covered_rows R (Builds R)).mpr
    (FinitePred.subset (covered_range hcov d) ?_)
  rintro row ⟨x, rfl⟩
  exact ⟨foldTree step x, hd x⟩

/-- Whenever the coarsest transfer row updates locally, `FiniteMemory R` coincides with
finite representability `Represented R (Builds R)` (allowing empty `Tree P`). -/
theorem finiteMemory_iff {R : Law P V} (h : Updates (TransferOn R (Builds R))) :
    FiniteMemory R ↔ Represented R (Builds R) := by
  constructor
  · exact represented_of_finiteMemory
  · intro hrep
    let Q : Type u := {row : Tree P → Prop // ∃ x : Tree P, TransferOn R (Builds R) x = row}
    let q : Tree P → Q := fun x => ⟨TransferOn R (Builds R) x, ⟨x, rfl⟩⟩
    have hq : Updates q := (updates_iff q).mpr fun a f g he =>
      Subtype.ext (h.node fun i => congrArg Subtype.val (he i))
    have hrows : Covered (fun row : Tree P → Prop => ∃ x, TransferOn R (Builds R) x = row) :=
      (represented_iff_covered_rows R (Builds R)).mp hrep
    have hcov : Covered (fun _ : Q => True) := by
      cases Classical.em (Nonempty (Tree P)) with
      | inl hne =>
        rcases hne with ⟨t⟩
        exact covered_subtype hrows (q t)
      | inr hempty =>
        refine ⟨[], fun z _ => ?_⟩
        rcases z.property with ⟨x, _⟩
        exact False.elim (hempty ⟨x⟩)
    rcases hq with ⟨step, hstep⟩
    refine ⟨Q, step, hcov, fun x y hxy => ?_⟩
    have hrow : TransferOn R (Builds R) x = TransferOn R (Builds R) y :=
      congrArg Subtype.val ((hstep x).symm.trans (hxy.trans (hstep y)))
    exact ((row_eq_iff R x y).mp hrow).1

/-- Whenever nonemptiness of `Tree P` yields finite ports, uniform finite testability
implies `FiniteMemory R`; this direction does not require finite per-tuple outputs
(`FiniteOutputs R`). -/
theorem finiteMemory_of_uniform (R : Law P V) (hp : Nonempty (Tree P) → FinitePorts P)
    (h : UniformTests R (Builds R)) : FiniteMemory R :=
  (finiteMemory_iff (rows_update (preservesInputs_of_ports R hp))).mpr
    ((uniformTests_iff R (Builds R)).mp h).1

/-- Under finite ports and finite local outputs, `FiniteMemory R` is equivalent to
uniform finite testability `UniformTests R (Builds R)`. -/
theorem finiteMemory_iff_uniform (R : Law P V) (hp : FinitePorts P) (hR : FiniteOutputs R) :
    FiniteMemory R ↔ UniformTests R (Builds R) :=
  (finiteMemory_iff (rows_update (preservesInputs_of_ports R (fun _ => hp)))).trans
    (uniformTests_trees_iff R hp hR).symm

end

/-! ## 4. Universal Signature-Level Boundaries Across All Local Laws

These three theorems characterize the signature `P` universally across all same-universe
local laws `R : Law P V`. They do not assert that every individual law on an infinite-port
signature fails, nor that the three properties are unconditionally equivalent on a single
fixed law `R`. -/

section

variable {S : Type u}

/-- Universal row-updatability boundary: every local law `R : Law P V` has locally
updatable transfer rows if and only if `Nonempty (Tree P) → FinitePorts P`. -/
theorem universal_rows_iff (P : S → Type u) :
    (∀ (V : Type u) (R : Law P V), Updates (TransferOn R (Builds R))) ↔
      (Nonempty (Tree P) → FinitePorts P) := by
  constructor
  · intro hall hne a
    apply Classical.byContradiction
    intro hinf
    rcases exists_leaf hne with ⟨b, hb⟩
    exact Height.rows_not_updatable hinf (Height.leaf_bounded hb)
      (hall (ULift.{u} Nat) (Height.law P))
  · intro hp V R
    exact rows_update (preservesInputs_of_ports R hp)

/-- Universal `supplyStep` boundary: folding `supplyStep R` reproduces
`lower R (Builds R t)` for every local law `R : Law P V` and every tree `t` if and only
if `Nonempty (Tree P) → FinitePorts P`. -/
theorem universal_supply_iff (P : S → Type u) :
    (∀ (V : Type u) (R : Law P V) (t : Tree P),
      foldTree (supplyStep R) t = lower R (Builds R t)) ↔
      (Nonempty (Tree P) → FinitePorts P) := by
  constructor
  · intro hall
    exact (universal_rows_iff P).mp fun V R =>
      rows_update ((fold_supply_iff R).mp (hall V R))
  · intro hp V R
    exact (fold_supply_iff R).mpr (preservesInputs_of_ports R hp)

/-- Universal finite-memory boundary: uniform finite testability implies `FiniteMemory R`
for every local law `R : Law P V` (without requiring `FiniteOutputs R`) if and only if
`Nonempty (Tree P) → FinitePorts P`. -/
theorem universal_finiteMemory_iff (P : S → Type u) :
    (∀ (V : Type u) (R : Law P V), UniformTests R (Builds R) → FiniteMemory R) ↔
      (Nonempty (Tree P) → FinitePorts P) := by
  constructor
  · intro hall hne a
    apply Classical.byContradiction
    intro hinf
    rcases exists_leaf hne with ⟨b, hb⟩
    rcases hall (ULift.{u} Nat) (Height.law P) (Height.uniformTests P) with ⟨Q, step, hcov, htr⟩
    have hu : Updates (foldTree step) := ⟨step, fun _ => rfl⟩
    have hobs : ∀ x y, foldTree step x = foldTree step y →
        (Height.Bounded x ↔ Height.Bounded y) := fun x y hxy =>
      ⟨(Height.transfer_iff x y).mp (htr x y hxy),
       (Height.transfer_iff y x).mp (htr y x hxy.symm)⟩
    exact Height.no_finite_update hinf (Height.leaf_bounded hb) hu hobs
      (FinitePred.subset hcov fun _ _ => trivial)
  · intro hp V R hunif
    exact finiteMemory_of_uniform R hp hunif

end

end Intrinsic.Formation
