import UniformTests
import TreeCopies

/-!
# After: Propagating Shared-Diagram Replacement Across Intermediate Open Layers

This module establishes that directional replacement across all well-founded shared
open-input diagrams (`TransferOn`) propagates through any well-founded intermediate
open-input layer `D : Diagram (OpenPorts P) M`, for an arbitrary partial,
nondeterministic formation law `R : Law P V` (with no totality, determinacy, or
finite-port assumptions):

- `Diagram.raiseInput` lifts a downstream open-input diagram `E : Diagram (OpenPorts P) N`
  to `Diagram (OpenPorts (OpenPorts P)) N` by shifting constructors `none ↦ none` and
  `some a ↦ some (some a)`, preserving `Earlier` well-foundedness (`earlier_wf_raiseInput`)
  and matching `pin (pin R v) z` feasibility with `pin R z` (`feasible_raiseInput`).
- `Diagram.after D R X` collects outputs of `D` reachable from source values in `X`.
  Splicing `D` into `E.raiseInput` characterizes `MayUse R (D.after R X) E` exactly
  (`mayUse_after_iff`), so any well-founded `D` preserves `TransferOn`
  (`transferOn_after`).
- Instantiating `D` with the sharing-free diagram of `(liftFrame e).put (inputSlot P)`
  yields `transferOn_put`: single-frame plugging `e.put` preserves `TransferOn R (Builds R)`
  unconditionally. Crucially, sibling subtrees `e.rest i` (`i ≠ e.port`) are not frozen
  to their original values; they may jointly re-select any values buildable by those
  same sibling subtrees.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u v

namespace Diagram

private def doubleOp {S : Type u} : Option S → Option (Option S)
  | none => none
  | some a => some (some a)

private def innerPort {S : Type u} (P : S → Type u) :
    ∀ k : Option S, OpenPorts (OpenPorts P) (doubleOp k) → OpenPorts P k
  | none, i => i
  | some _, i => i

section

variable {S N M V : Type u} {P : S → Type u}

/-- Lift an open-input diagram `E` over `OpenPorts P` to a doubly-open diagram over
`OpenPorts (OpenPorts P)` whose outer open input (`none`) replaces `E`'s open input
and whose internal constructors are shifted to `some (some a)`. -/
def raiseInput (E : Diagram (OpenPorts P) N) : Diagram (OpenPorts (OpenPorts P)) N where
  root := E.root
  op n := doubleOp (E.op n)
  src n i := E.src n (innerPort P (E.op n) i)

/-- Every immediate prerequisite edge of `E.raiseInput` is already an edge of `E`. -/
theorem earlier_raiseInput (E : Diagram (OpenPorts P) N) {m n : N}
    (h : E.raiseInput.Earlier m n) : E.Earlier m n :=
  let ⟨i, hi⟩ := h
  ⟨innerPort P (E.op n) i, hi⟩

/-- `raiseInput` preserves well-foundedness of `Earlier`. -/
theorem earlier_wf_raiseInput (E : Diagram (OpenPorts P) N) (hw : WellFounded E.Earlier) :
    WellFounded E.raiseInput.Earlier := by
  have hsub : Subrelation E.raiseInput.Earlier E.Earlier := by
    intro _ _ h
    exact E.earlier_raiseInput h
  exact Subrelation.wf hsub hw

private theorem pin_pin_doubleOp (R : Law P V) (v z : V) (k : Option S)
    (g : OpenPorts P k → V) (x : V) :
    pin (pin R v) z (doubleOp k) (fun i => g (innerPort P k i)) x ↔ pin R z k g x := by
  cases k <;> exact Iff.rfl

/-- Runs of `E.raiseInput` under `pin (pin R v) z` coincide pointwise with runs of `E`
under `pin R z` (independent of the inner pinned value `v`). -/
theorem runs_raiseInput_iff (E : Diagram (OpenPorts P) N) (R : Law P V) (v z : V) (f : N → V) :
    E.raiseInput.Runs (pin (pin R v) z) f ↔ E.Runs (pin R z) f := by
  constructor
  · intro h n
    exact (pin_pin_doubleOp R v z (E.op n) (fun i => f (E.src n i)) (f n)).mp (h n)
  · intro h n
    exact (pin_pin_doubleOp R v z (E.op n) (fun i => f (E.src n i)) (f n)).mpr (h n)

/-- Feasibility of `E.raiseInput` under `pin (pin R v) z` coincides with feasibility of
`E` under `pin R z`. -/
theorem feasible_raiseInput (E : Diagram (OpenPorts P) N) (R : Law P V) (v z : V) :
    E.raiseInput.Feasible (pin (pin R v) z) ↔ E.Feasible (pin R z) :=
  ⟨fun ⟨f, hf⟩ => ⟨f, (E.runs_raiseInput_iff R v z f).mp hf⟩,
   fun ⟨f, hf⟩ => ⟨f, (E.runs_raiseInput_iff R v z f).mpr hf⟩⟩

/-- Image of a source value set `X` through an intermediate open-input diagram `D`
under law `R`: values `z` output by `D` when its open input is pinned to some `v ∈ X`. -/
def after (D : Diagram (OpenPorts P) M) (R : Law P V) (X : V → Prop) (z : V) : Prop :=
  ∃ v, X v ∧ D.outputs (pin R v) z

/-- Feeding `D.after R X` into a downstream open-input diagram `E` is equivalent to
feeding `X` directly into the spliced open-input diagram `D.splice E.raiseInput`. -/
theorem mayUse_after_iff (D : Diagram (OpenPorts P) M) (E : Diagram (OpenPorts P) N)
    (R : Law P V) (X : V → Prop) :
    MayUse R (D.after R X) E ↔ MayUse R X (D.splice E.raiseInput) := by
  constructor
  · rintro ⟨z, ⟨v, hv, hz⟩, hE⟩
    refine ⟨v, hv, (D.feasible_splice E.raiseInput (pin R v)).mpr ?_⟩
    exact ⟨z, hz, (E.feasible_raiseInput R v z).mpr hE⟩
  · rintro ⟨v, hv, hspl⟩
    rcases (D.feasible_splice E.raiseInput (pin R v)).mp hspl with ⟨z, hz, hE⟩
    exact ⟨z, ⟨v, hv, hz⟩, (E.feasible_raiseInput R v z).mp hE⟩

/-- Any well-founded intermediate open-input diagram `D` propagates directional
shared-diagram replacement `TransferOn` from `X` to `D.after R ∘ X`, with no totality,
determinacy, or finite-port assumptions on `R` or `P`. -/
theorem transferOn_after {H : Type v} (D : Diagram (OpenPorts P) M)
    (hw : WellFounded D.Earlier) {R : Law P V} {X : H → V → Prop} {x y : H}
    (h : TransferOn R X x y) :
    TransferOn R (fun t => D.after R (X t)) x y := by
  intro K E hwE hx
  have hwf : WellFounded (D.splice E.raiseInput).Earlier :=
    D.earlier_wf_splice E.raiseInput hw (E.earlier_wf_raiseInput hwE)
  exact (D.mayUse_after_iff E R (X y)).mpr
    (h (Sum M (Body E.raiseInput)) (D.splice E.raiseInput) hwf
      ((D.mayUse_after_iff E R (X x)).mp hx))

end

end Diagram

section

variable {S : Type u} {P : S → Type u} {V : Type u}

private theorem after_frameDiagram (R : Law P V) (e : Frame P) (t : Tree P) :
    (treeCopy ((liftFrame e).put (inputSlot P))).2.after R (Builds R t) =
      Builds R (e.put t) := by
  funext z
  apply propext
  have hout := (treeCopy_spec ((liftFrame e).put (inputSlot P))).2.2.2 V
  have hput : (liftFrame e).put (inputSlot P) =
      Tree.node (some e.op) (replace (fun j => liftTree (e.rest j)) e.port (inputSlot P)) :=
    rfl
  constructor
  · rintro ⟨v, hv, hz⟩
    have hb : Builds (pin R v) ((liftFrame e).put (inputSlot P)) z := (hout (pin R v) z).mp hz
    rw [hput, builds_node] at hb
    rcases hb with ⟨g, hR, hkids⟩
    rw [Frame.put, builds_node]
    refine ⟨g, hR, fun i => ?_⟩
    by_cases hi : i = e.port
    · rw [hi, replace_self]
      have hslot := hkids e.port
      rw [replace_self] at hslot
      rw [(builds_inputSlot R v (g e.port)).mp hslot]
      exact hv
    · rw [replace_other e.rest t hi]
      have hoth := hkids i
      rw [replace_other (A := OpenPorts P (some e.op)) (fun j => liftTree (e.rest j)) (inputSlot P) hi] at hoth
      exact (builds_liftTree R v (e.rest i) (g i)).mp hoth
  · intro hz
    rw [Frame.put, builds_node] at hz
    rcases hz with ⟨g, hR, hkids⟩
    have hv : Builds R t (g e.port) := by
      have h' := hkids e.port
      rw [replace_self] at h'
      exact h'
    refine ⟨g e.port, hv, (hout (pin R (g e.port)) z).mpr ?_⟩
    rw [hput, builds_node]
    refine ⟨g, hR, fun (i : P e.op) => ?_⟩
    by_cases hi : i = e.port
    · rw [hi, replace_self]
      exact (builds_inputSlot R (g e.port) (g e.port)).mpr rfl
    · rw [replace_other (A := OpenPorts P (some e.op)) (fun j => liftTree (e.rest j)) (inputSlot P) hi]
      have hoth := hkids i
      rw [replace_other e.rest t hi] at hoth
      exact (builds_liftTree R (g e.port) (e.rest i) (g i)).mpr hoth

/-- Single-hole frame composition preserves directional shared-diagram replacement
`TransferOn R (Builds R)` for arbitrary partial, nondeterministic laws `R` and arbitrary
port types `P`. Sibling subtrees `e.rest i` (`i ≠ e.port`) need not keep their prior
outputs and may jointly re-select any values still buildable by those sibling subtrees. -/
theorem transferOn_put {R : Law P V} {x y : Tree P}
    (h : TransferOn R (Builds R) x y) (e : Frame P) :
    TransferOn R (Builds R) (e.put x) (e.put y) := by
  let D := (treeCopy ((liftFrame e).put (inputSlot P))).2
  have hw : WellFounded D.Earlier := (treeCopy_spec ((liftFrame e).put (inputSlot P))).2.1
  have hx : D.after R (Builds R x) = Builds R (e.put x) := after_frameDiagram R e x
  have hy : D.after R (Builds R y) = Builds R (e.put y) := after_frameDiagram R e y
  intro M E hwE hEx
  have hstep : MayUse R (D.after R (Builds R x)) E → MayUse R (D.after R (Builds R y)) E :=
    D.transferOn_after hw h M E hwE
  rw [hx, hy] at hstep
  exact hstep hEx

end

end Intrinsic.Formation
