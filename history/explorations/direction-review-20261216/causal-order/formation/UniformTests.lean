import Locality
import TreeDiagram

/-!
# UniformTests: Fixed Finite Test Families and Finite Representability

This module characterizes when a single fixed finite family of finite well-founded
open-input diagrams captures the full directional replacement preorder `TransferOn R X`
across all pairs of histories `(x, y)` in an arbitrary index type `H : Type v`, with
no preset quotient, representatives, readout table, reachability, time, or computability
assumptions:

- `TransferOn R X x y` asserts that every well-founded open-input diagram feasible from
  `X x` remains feasible from `X y` (equivalent to pointwise `Relabels`-covering via
  `mayUse_imp_iff`).
- `Represented R X` asserts only that every history is mutually `TransferOn`-replaceable
  with some member of a fixed finite list `l : List H`.
- `FiniteExperiment P` packages an actual well-founded, finitely covered (`Covered`)
  open-input diagram, with `answer` given by `MayUse`.
- `UniformTests R X` fixes a single finite list `ts : List (FiniteExperiment P)` first,
  and asks that for all `x, y : H`, `TransferOn R X x y` holds iff every test in `ts`
  answered positively by `X x` is also answered positively by `X y`.
- `uniformTests_iff` proves unconditionally (without finite ports, finite outputs, or
  finite carrier) that `UniformTests R X` holds iff `Represented R X` holds and pairwise
  `FiniteTransfer` implies `TransferOn` across `H`.
- `uniformTests_iff_represented` discharges the second condition via `finiteTransfer_iff_all`
  under `FinitePorts P`, `FiniteOutputs R`, and `∀ y, Covered (X y)`.
- `uniformTests_trees_iff` and `uniformTests_upstream_iff` remove the abstract per-history
  finiteness assumption for genuinely formed histories: for `H = Tree P` and `X = Builds R`,
  `tree_diagram` and `outputs_covered` yield `Covered (Builds R t)` on real diagrams; for
  any family of upstream diagrams `D x`, `Acc (D x).Earlier (D x).root` suffices.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u v

/-- A finite well-founded open-input diagram serving as a single downstream experiment. -/
structure FiniteExperiment {S : Type u} (P : S → Type u) : Type (u + 1) where
  Node : Type u
  diag : Diagram (OpenPorts P) Node
  wf : WellFounded diag.Earlier
  covered : Covered (fun _ : Node => True)

/-- Result of running a finite open-input experiment `t` on source set `Y` under law `R`. -/
def FiniteExperiment.answer {S : Type u} {P : S → Type u} {V : Type u}
    (t : FiniteExperiment P) (R : Law P V) (Y : V → Prop) : Prop :=
  MayUse R Y t.diag

section

variable {S : Type u} {P : S → Type u} {V : Type u} {H : Type v}

/-- `x` can be replaced by `y` across all well-founded open-input diagrams under `R`. -/
def TransferOn (R : Law P V) (X : H → V → Prop) (x y : H) : Prop :=
  ∀ (M : Type u) (E : Diagram (OpenPorts P) M),
    WellFounded E.Earlier → MayUse R (X x) E → MayUse R (X y) E

/-- `TransferOn` is reflexive. -/
theorem transferOn_refl (R : Law P V) (X : H → V → Prop) (x : H) :
    TransferOn R X x x :=
  fun _ _ _ h => h

/-- `TransferOn` is transitive. -/
theorem transferOn_trans {R : Law P V} {X : H → V → Prop} {x y z : H}
    (hxy : TransferOn R X x y) (hyz : TransferOn R X y z) :
    TransferOn R X x z :=
  fun M E hw hx => hyz M E hw (hxy M E hw hx)

/-- `TransferOn` coincides with pointwise `Relabels`-covering of `X x` by `X y`. -/
theorem transferOn_iff_relabels (R : Law P V) (X : H → V → Prop) (x y : H) :
    TransferOn R X x y ↔ ∀ v, X x v → ∃ w, X y w ∧ Relabels R v w :=
  mayUse_imp_iff R (X x) (X y)

/-- Every history in `H` is mutually `TransferOn`-replaceable with some entry of a fixed
finite list `l : List H`. -/
def Represented (R : Law P V) (X : H → V → Prop) : Prop :=
  ∃ l : List H, ∀ x : H, ∃ r, r ∈ l ∧ TransferOn R X x r ∧ TransferOn R X r x

/-- A single fixed finite family of finite well-founded open-input experiments captures
the directional replacement preorder `TransferOn R X` across all pairs of histories. -/
def UniformTests (R : Law P V) (X : H → V → Prop) : Prop :=
  ∃ ts : List (FiniteExperiment P),
    ∀ x y : H, TransferOn R X x y ↔
      ∀ t, t ∈ ts → t.answer R (X x) → t.answer R (X y)

private theorem finite_profile_reps (R : Law P V) (X : H → V → Prop) :
    ∀ (ts : List (FiniteExperiment P)) (A : H → Prop),
      ∃ l : List H, ∀ x, A x →
        ∃ r, r ∈ l ∧ A r ∧ ∀ t, t ∈ ts → (t.answer R (X x) ↔ t.answer R (X r)) := by
  intro ts
  induction ts with
  | nil =>
    intro A
    cases Classical.em (∃ x, A x) with
    | inl hne =>
      rcases hne with ⟨r₀, hr₀⟩
      exact ⟨[r₀], fun _ _ => ⟨r₀, List.Mem.head [], hr₀, fun _ ht => by cases ht⟩⟩
    | inr hnone =>
      exact ⟨[], fun x hx => False.elim (hnone ⟨x, hx⟩)⟩
  | cons t₀ rest ih =>
    intro A
    rcases ih (fun x => A x ∧ t₀.answer R (X x)) with ⟨l₁, hl₁⟩
    rcases ih (fun x => A x ∧ ¬ t₀.answer R (X x)) with ⟨l₂, hl₂⟩
    refine ⟨l₁ ++ l₂, fun x hx => ?_⟩
    cases Classical.em (t₀.answer R (X x)) with
    | inl hpos =>
      rcases hl₁ x ⟨hx, hpos⟩ with ⟨r, hr, ⟨hAr, hrpos⟩, hrest⟩
      refine ⟨r, List.mem_append.mpr (Or.inl hr), hAr, fun t ht => ?_⟩
      cases List.mem_cons.mp ht with
      | inl heq =>
        rw [heq]
        exact ⟨fun _ => hrpos, fun _ => hpos⟩
      | inr hmem =>
        exact hrest t hmem
    | inr hneg =>
      rcases hl₂ x ⟨hx, hneg⟩ with ⟨r, hr, ⟨hAr, hrneg⟩, hrest⟩
      refine ⟨r, List.mem_append.mpr (Or.inr hr), hAr, fun t ht => ?_⟩
      cases List.mem_cons.mp ht with
      | inl heq =>
        rw [heq]
        exact ⟨fun h => False.elim (hneg h), fun h => False.elim (hrneg h)⟩
      | inr hmem =>
        exact hrest t hmem

private theorem exists_sep_experiment {R : Law P V} {X : H → V → Prop}
    (hfin : ∀ x y, FiniteTransfer R (X x) (X y) → TransferOn R X x y)
    {r s : H} (hnot : ¬ TransferOn R X r s) :
    ∃ t : FiniteExperiment P, t.answer R (X r) ∧ ¬ t.answer R (X s) := by
  have hnf : ¬ FiniteTransfer R (X r) (X s) := fun hf => hnot (hfin r s hf)
  exact Classical.byContradiction fun hno =>
    hnf fun M E hw hcov hr =>
      Classical.byContradiction fun hns =>
        hno ⟨{ Node := M, diag := E, wf := hw, covered := hcov }, hr, hns⟩

/-- Exact unconditional characterization of uniform finite testability: a single fixed
finite family of finite well-founded open diagrams captures `TransferOn R X` across all
history pairs iff the mutual-replacement classes are finitely represented and pairwise
finite-diagram transfer implies full well-founded transfer. -/
theorem uniformTests_iff (R : Law P V) (X : H → V → Prop) :
    UniformTests R X ↔
      Represented R X ∧ ∀ x y, FiniteTransfer R (X x) (X y) → TransferOn R X x y := by
  constructor
  · rintro ⟨ts, hts⟩
    refine ⟨?_, fun x y hfin => (hts x y).mpr fun t _ htx =>
      hfin t.Node t.diag t.wf t.covered htx⟩
    rcases finite_profile_reps R X ts (fun _ => True) with ⟨l, hl⟩
    refine ⟨l, fun x => ?_⟩
    rcases hl x trivial with ⟨r, hrl, _, hiff⟩
    exact ⟨r, hrl,
      (hts x r).mpr fun t ht htx => (hiff t ht).mp htx,
      (hts r x).mpr fun t ht htr => (hiff t ht).mpr htr⟩
  · rintro ⟨⟨l, hl⟩, hfin⟩
    have hpair : ∀ p : H × H, ∃ ts : List (FiniteExperiment P),
        ¬ TransferOn R X p.1 p.2 →
          ∃ t, t ∈ ts ∧ t.answer R (X p.1) ∧ ¬ t.answer R (X p.2) := by
      rintro ⟨r, s⟩
      cases Classical.em (TransferOn R X r s) with
      | inl htr => exact ⟨[], fun hnot => False.elim (hnot htr)⟩
      | inr hnot =>
        rcases exists_sep_experiment hfin hnot with ⟨t, hr, hns⟩
        exact ⟨[t], fun _ => ⟨t, List.Mem.head [], hr, hns⟩⟩
    rcases Classical.axiomOfChoice hpair with ⟨f, hf⟩
    let ts : List (FiniteExperiment P) :=
      l.flatMap (fun r => l.flatMap (fun s => f (r, s)))
    refine ⟨ts, fun x y =>
      ⟨fun hxy t _ htx => hxy t.Node t.diag t.wf htx, fun htests => ?_⟩⟩
    rcases hl x with ⟨r, hrl, hxr, hrx⟩
    rcases hl y with ⟨s, hsl, hys, hsy⟩
    have hrs : TransferOn R X r s := Classical.byContradiction fun hnot => by
      rcases hf (r, s) hnot with ⟨t, htf, htr, hns⟩
      have htts : t ∈ ts :=
        List.mem_flatMap.mpr ⟨r, hrl, List.mem_flatMap.mpr ⟨s, hsl, htf⟩⟩
      have htx : t.answer R (X x) := hrx t.Node t.diag t.wf htr
      have hty : t.answer R (X y) := htests t htts htx
      have htys : t.answer R (X s) := hys t.Node t.diag t.wf hty
      exact hns htys
    exact transferOn_trans hxr (transferOn_trans hrs hsy)

/-- Under finite ports, finite local outputs, and finitely covered per-history output sets,
uniform finite testability is equivalent to finite representability. -/
theorem uniformTests_iff_represented (R : Law P V) (X : H → V → Prop)
    (hp : FinitePorts P) (hr : FiniteOutputs R) (hy : ∀ y, Covered (X y)) :
    UniformTests R X ↔ Represented R X :=
  (uniformTests_iff R X).trans
    ⟨fun h => h.1,
     fun hrep => ⟨hrep, fun x y hfin =>
       (finiteTransfer_iff_all R (X x) (X y) hp hr (hy y)).mp hfin⟩⟩

/-- Under finite ports and finite local outputs, the values built by any formation tree
are finitely covered, via its faithful diagram realization `tree_diagram`. -/
theorem builds_covered {R : Law P V} (hp : FinitePorts P) (hr : FiniteOutputs R)
    (t : Tree P) : Covered (Builds R t) := by
  rcases tree_diagram t with ⟨N, D, _, hw, _, hout⟩
  rcases outputs_covered hp hr D (hw.apply D.root) with ⟨l, hl⟩
  exact ⟨l, fun v hv => hl v ((hout V R v).mpr hv)⟩

/-- For formation trees `H = Tree P` with produced value sets `X = Builds R`, finite
ports and finite local outputs alone equate uniform finite testability with finite
representability (no extra per-history finiteness assumption is needed). -/
theorem uniformTests_trees_iff (R : Law P V) (hp : FinitePorts P) (hr : FiniteOutputs R) :
    UniformTests R (Builds R) ↔ Represented R (Builds R) :=
  uniformTests_iff_represented R (Builds R) hp hr (builds_covered hp hr)

/-- For any family of upstream diagrams `D x`, `TransferOn` coincides with preserving
spliced feasibility across all well-founded downstream open diagrams. -/
theorem transferOn_upstream_iff_splice (R : Law P V)
    {Node : H → Type u} (D : ∀ x : H, Diagram P (Node x)) (x y : H) :
    TransferOn R (fun z => (D z).outputs R) x y ↔
      ∀ (M : Type u) (E : Diagram (OpenPorts P) M),
        WellFounded E.Earlier → ((D x).splice E).Feasible R → ((D y).splice E).Feasible R := by
  constructor
  · intro h M E hw hfeas
    exact ((D y).feasible_splice E R).mpr (h M E hw (((D x).feasible_splice E R).mp hfeas))
  · intro h M E hw hmay
    exact ((D y).feasible_splice E R).mp (h M E hw (((D x).feasible_splice E R).mpr hmay))

/-- For any family of upstream diagrams `D x` whose roots each have a well-founded
predecessor cone (`Acc (D x).Earlier (D x).root`), finite ports and finite local
outputs equate uniform finite testability with finite representability. -/
theorem uniformTests_upstream_iff (R : Law P V) (hp : FinitePorts P) (hr : FiniteOutputs R)
    {Node : H → Type u} (D : ∀ x : H, Diagram P (Node x))
    (hw : ∀ x : H, Acc (D x).Earlier (D x).root) :
    UniformTests R (fun x => (D x).outputs R) ↔ Represented R (fun x => (D x).outputs R) :=
  uniformTests_iff_represented R (fun x => (D x).outputs R) hp hr
    (fun y => outputs_covered hp hr (D y) (hw y))

end

end Intrinsic.Formation
