import Splicing
import SharedOrigin
import FiniteRange
import SharedSubstitution

/-!
# TreeDiagram: Faithful Realization of Formation Trees and Single-Hole Contexts

Every formation tree `t : Tree P` is realized by a rooted, well-founded,
sharing-free diagram `D : Diagram P N` of real nodes whose root outputs under
every formation law `R : Law P V` coincide with `Builds R t` (`tree_diagram`).
Internally, `TreeDiag.before_iff` shows that existence of a non-root run
(`D.RunsOn R (fun n => n ≠ D.root)`) is equivalent to simultaneous possibility
of the immediate inputs of `t` given a value `v : V` to occupy `D.root` (since a
run assignment `N → V` is total). `NoSharing` is recovered directly from the
universal feasibility criterion `Diagram.forall_feasible_iff` at
`L := fun _ => True`, and `FinitePorts P` finitely covers any rooted
well-founded diagram (`Diagram.covered_of_rooted`).

Applying the same construction to the open tree
`plug (c.map liftFrame) (inputSlot P)` shows that every single-hole path
context `c : List (Frame P)` is realized by a single rooted, well-founded,
sharing-free open diagram `D : Diagram (OpenPorts P) N` testing
`Possible R (plug c t)` via `MayUse R (Builds R t) D` uniformly across all laws
`R` and trees `t` (`context_diagram_unbounded`, and finitely covered under
`FinitePorts P` via `context_diagram`). For a final frame `e`, the same diagram
for `c ++ [e]` simultaneously characterizes before-root feasibility on
`fun m => m ≠ D.root` via `MayOn` as `Ready (Possible R) e ∧ Possible R (plug c x)`
and full feasibility via `MayUse` as `Possible R (plug (c ++ [e]) x)`
(`context_diagram_last`); here the root-occupying value `v : V` needed by
`TreeDiag.before_iff` is supplied by `Builds R x v`, so the public theorems do
not require `Nonempty V`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

private def inputsPossible {S : Type u} {P : S → Type u} {V : Type u}
    (R : Law P V) : Tree P → Prop
  | .node _ f => ∀ i, Possible R (f i)

private structure TreeDiag {S : Type u} (P : S → Type u) (t : Tree P) : Type (u + 1) where
  Node : Type u
  diag : Diagram P Node
  rooted : diag.Rooted
  wf : WellFounded diag.Earlier
  outputs_iff : ∀ (V : Type u) (R : Law P V) (v : V), diag.outputs R v ↔ Builds R t v
  before_iff : ∀ (V : Type u) (R : Law P V) (_v : V),
    (∃ g, diag.RunsOn R (fun n => n ≠ diag.root) g) ↔ inputsPossible R t

section

variable {S : Type u} {P : S → Type u}

private def combineDiag (a : S) {N : P a → Type u} (D : ∀ i : P a, Diagram P (N i)) :
    Diagram P (Option (Σ i : P a, N i)) where
  root := none
  op := fun
    | none => a
    | some x => (D x.1).op x.2
  src := fun
    | none => fun i => some ⟨i, (D i).root⟩
    | some x => fun j => some ⟨x.1, (D x.1).src x.2 j⟩

private theorem combineDiag_at_some (a : S) {N : P a → Type u}
    (D : ∀ i : P a, Diagram P (N i)) (i : P a) {n : N i} {p : Addr P}
    (h : (D i).At n p) :
    (combineDiag a D).At (some ⟨i, n⟩) (p ++ [⟨a, i⟩]) := by
  induction h with
  | root =>
    exact (Diagram.At.root (D := combineDiag a D)).down i
  | down _ j ih =>
    exact ih.down j

private theorem combineDiag_rooted (a : S) {N : P a → Type u}
    (D : ∀ i : P a, Diagram P (N i)) (hroot : ∀ i, (D i).Rooted) :
    (combineDiag a D).Rooted := by
  intro x
  cases x with
  | none => exact ⟨[], Diagram.At.root⟩
  | some p =>
    rcases p with ⟨i, n⟩
    rcases hroot i n with ⟨addr, haddr⟩
    exact ⟨addr ++ [⟨a, i⟩], combineDiag_at_some a D i haddr⟩

private theorem combineDiag_wf (a : S) {N : P a → Type u}
    (D : ∀ i : P a, Diagram P (N i)) (hw : ∀ i, WellFounded (D i).Earlier) :
    WellFounded (combineDiag a D).Earlier := by
  have hsome : ∀ (i : P a) (n : N i), Acc (combineDiag a D).Earlier (some ⟨i, n⟩) := by
    intro i n
    refine (hw i).induction (C := fun m => Acc (combineDiag a D).Earlier (some ⟨i, m⟩)) n ?_
    intro m ih
    refine Acc.intro (r := (combineDiag a D).Earlier) (some ⟨i, m⟩) ?_
    rintro y ⟨j, rfl⟩
    exact ih ((D i).src m j) ⟨j, rfl⟩
  refine WellFounded.intro fun x => ?_
  cases x with
  | some p =>
    rcases p with ⟨i, n⟩
    exact hsome i n
  | none =>
    refine Acc.intro (r := (combineDiag a D).Earlier) none ?_
    rintro y ⟨i, rfl⟩
    exact hsome i (D i).root

private theorem combineDiag_outputs_iff (a : S) {N : P a → Type u}
    (D : ∀ i : P a, Diagram P (N i)) {V : Type u} (R : Law P V) (v : V) :
    (combineDiag a D).outputs R v ↔
      ∃ h : P a → V, R a h v ∧ ∀ i, (D i).outputs R (h i) := by
  constructor
  · rintro ⟨g, hg, hroot⟩
    have hroot' : g none = v := hroot
    refine ⟨fun i => g (some ⟨i, (D i).root⟩), ?_, fun i => ?_⟩
    · have h0 : R a (fun i => g (some ⟨i, (D i).root⟩)) (g none) := hg none
      rw [hroot'] at h0
      exact h0
    · exact ⟨fun n => g (some ⟨i, n⟩), fun n => hg (some ⟨i, n⟩), rfl⟩
  · rintro ⟨h, hR, hkids⟩
    have hchoose : ∀ i : P a, ∃ fi : N i → V, (D i).Runs R fi ∧ fi (D i).root = h i := hkids
    rcases Classical.axiomOfChoice hchoose with ⟨f, hf⟩
    let g : Option (Σ i : P a, N i) → V := fun
      | none => v
      | some x => f x.1 x.2
    refine ⟨g, fun x => ?_, rfl⟩
    cases x with
    | none =>
      have hsrc : (fun i => g (some ⟨i, (D i).root⟩)) = h :=
        funext fun i => (hf i).2
      change R a (fun i => g (some ⟨i, (D i).root⟩)) v
      rw [hsrc]
      exact hR
    | some p =>
      exact (hf p.1).1 p.2

private theorem combineDiag_before_iff (a : S) {N : P a → Type u}
    (D : ∀ i : P a, Diagram P (N i)) {V : Type u} (R : Law P V) (v : V) :
    (∃ g, (combineDiag a D).RunsOn R (fun n => n ≠ (combineDiag a D).root) g) ↔
      ∀ i, (D i).Feasible R := by
  constructor
  · rintro ⟨g, hg⟩ i
    refine ⟨fun n => g (some ⟨i, n⟩), fun n => ?_⟩
    exact hg (some ⟨i, n⟩) (fun h => by cases h)
  · intro hkids
    have hchoose : ∀ i : P a, ∃ fi : N i → V, (D i).Runs R fi := hkids
    rcases Classical.axiomOfChoice hchoose with ⟨f, hf⟩
    let g : Option (Σ i : P a, N i) → V := fun
      | none => v
      | some x => f x.1 x.2
    refine ⟨g, fun x hx => ?_⟩
    cases x with
    | none => exact False.elim (hx rfl)
    | some p => exact hf p.1 p.2

private theorem nonempty_treeDiag (t : Tree P) : Nonempty (TreeDiag P t) := by
  induction t with
  | node a f ih =>
    let sub : ∀ i : P a, TreeDiag P (f i) := fun i => Classical.choice (ih i)
    let N : P a → Type u := fun i => (sub i).Node
    let D : ∀ i : P a, Diagram P (N i) := fun i => (sub i).diag
    have hout : ∀ (V : Type u) (R : Law P V) (v : V),
        (combineDiag a D).outputs R v ↔ Builds R (.node a f) v := by
      intro V R v
      rw [combineDiag_outputs_iff a D R v, builds_node]
      constructor
      · rintro ⟨h, hR, hkids⟩
        exact ⟨h, hR, fun i => ((sub i).outputs_iff V R (h i)).mp (hkids i)⟩
      · rintro ⟨h, hR, hkids⟩
        exact ⟨h, hR, fun i => ((sub i).outputs_iff V R (h i)).mpr (hkids i)⟩
    have hbef : ∀ (V : Type u) (R : Law P V) (v : V),
        (∃ g, (combineDiag a D).RunsOn R (fun n => n ≠ (combineDiag a D).root) g) ↔
          inputsPossible R (.node a f) := by
      intro V R v
      rw [combineDiag_before_iff a D R v]
      change (∀ i, (D i).Feasible R) ↔ ∀ i, Possible R (f i)
      constructor
      · intro h i
        rcases ((D i).feasible_iff_exists_output R).mp (h i) with ⟨w, hw⟩
        exact ⟨w, ((sub i).outputs_iff V R w).mp hw⟩
      · intro h i
        rcases h i with ⟨w, hw⟩
        exact ((D i).feasible_iff_exists_output R).mpr ⟨w, ((sub i).outputs_iff V R w).mpr hw⟩
    exact ⟨{
      Node := Option (Σ i : P a, N i)
      diag := combineDiag a D
      rooted := combineDiag_rooted a D (fun i => (sub i).rooted)
      wf := combineDiag_wf a D (fun i => (sub i).wf)
      outputs_iff := hout
      before_iff := hbef
    }⟩

private theorem TreeDiag.noSharing {t : Tree P} (T : TreeDiag P t) : T.diag.NoSharing := by
  rcases T.diag.unfolds_iff.mpr T.wf with ⟨_, hu⟩
  have hL : Hereditary (fun _ : Tree P => True) := by
    intro _ _ _ _
    exact trivial
  have hall : ∀ (V : Type u) (R : Law P V), (∀ w, Possible R w ↔ True) → T.diag.Feasible R := by
    intro V R hR
    rcases (hR t).mpr trivial with ⟨v, hv⟩
    exact (T.diag.feasible_iff_exists_output R).mpr ⟨v, (T.outputs_iff V R v).mpr hv⟩
  exact ((T.diag.forall_feasible_iff (L := fun _ => True) hL T.rooted hu).mp hall).2

/-- Every rooted, well-founded diagram over finitely-ported constructors has a
finitely covered node set. -/
theorem Diagram.covered_of_rooted {N : Type u} (D : Diagram P N) (hp : FinitePorts P)
    (hroot : D.Rooted) (hw : WellFounded D.Earlier) : Covered (fun _ : N => True) := by
  rcases finite_closed_cover_gen hp D hw [D.root] with ⟨A, hcl, ⟨l, hl⟩, hmem⟩
  have hAt : ∀ {n : N} {p : Addr P}, D.At n p → A n := by
    intro n p h
    induction h with
    | root => exact hmem D.root (List.Mem.head [])
    | @down m _ _ i ih => exact hcl m ih i
  refine ⟨l, fun n _ => ?_⟩
  rcases hroot n with ⟨p, hnp⟩
  exact hl n (hAt hnp)

/-- Every formation tree `t : Tree P` is faithfully realized by a rooted,
well-founded, sharing-free diagram of real nodes whose root outputs under every
law `R` coincide with `Builds R t`. -/
theorem tree_diagram (t : Tree P) :
    ∃ (N : Type u) (D : Diagram P N), D.Rooted ∧ WellFounded D.Earlier ∧ D.NoSharing ∧
      ∀ (V : Type u) (R : Law P V) (v : V), D.outputs R v ↔ Builds R t v := by
  rcases nonempty_treeDiag t with ⟨T⟩
  exact ⟨T.Node, T.diag, T.rooted, T.wf, T.noSharing, T.outputs_iff⟩

private theorem treeDiag_context_mayUse_iff (c : List (Frame P))
    (T : TreeDiag (OpenPorts P) (plug (c.map liftFrame) (inputSlot P)))
    {V : Type u} (R : Law P V) (t : Tree P) :
    MayUse R (Builds R t) T.diag ↔ Possible R (plug c t) := by
  rw [possible_plug_iff_hit]
  constructor
  · rintro ⟨v, hv, hfeas⟩
    rcases (T.diag.feasible_iff_exists_output (pin R v)).mp hfeas with ⟨w, hwD⟩
    have hpos : Possible (pin R v) (plug (c.map liftFrame) (inputSlot P)) :=
      ⟨w, (T.outputs_iff V (pin R v) w).mp hwD⟩
    exact ⟨v, hv, (possible_plug_liftFrame_inputSlot R v c).mp hpos⟩
  · rintro ⟨v, hv, hres⟩
    have hpos : Possible (pin R v) (plug (c.map liftFrame) (inputSlot P)) :=
      (possible_plug_liftFrame_inputSlot R v c).mpr hres
    rcases hpos with ⟨w, hwB⟩
    exact ⟨v, hv, (T.diag.feasible_iff_exists_output (pin R v)).mpr
      ⟨w, (T.outputs_iff V (pin R v) w).mpr hwB⟩⟩

/-- Every single-hole path context `c : List (Frame P)` is realized by a single
rooted, well-founded, sharing-free open diagram `D : Diagram (OpenPorts P) N`
testing `Possible R (plug c t)` via `MayUse R (Builds R t) D` uniformly for all
laws `R` and trees `t`, without assuming `FinitePorts P`. -/
theorem context_diagram_unbounded (c : List (Frame P)) :
    ∃ (N : Type u) (D : Diagram (OpenPorts P) N), D.Rooted ∧ WellFounded D.Earlier ∧ D.NoSharing ∧
      ∀ (V : Type u) (R : Law P V) (t : Tree P), MayUse R (Builds R t) D ↔ Possible R (plug c t) := by
  rcases nonempty_treeDiag (plug (c.map liftFrame) (inputSlot P)) with ⟨T⟩
  exact ⟨T.Node, T.diag, T.rooted, T.wf, T.noSharing,
    fun _ R t => treeDiag_context_mayUse_iff c T R t⟩

/-- Under `FinitePorts P`, every single-hole path context `c : List (Frame P)`
is realized by a single finite, rooted, well-founded, sharing-free open diagram
`D : Diagram (OpenPorts P) N` testing `Possible R (plug c t)` via
`MayUse R (Builds R t) D` uniformly for all laws `R` and trees `t`. -/
theorem context_diagram (hp : FinitePorts P) (c : List (Frame P)) :
    ∃ (N : Type u) (D : Diagram (OpenPorts P) N), D.Rooted ∧ WellFounded D.Earlier ∧ D.NoSharing ∧
      Covered (fun _ : N => True) ∧
      ∀ (V : Type u) (R : Law P V) (t : Tree P), MayUse R (Builds R t) D ↔ Possible R (plug c t) := by
  rcases context_diagram_unbounded c with ⟨N, D, hroot, hw, hns, hmay⟩
  exact ⟨N, D, hroot, hw, hns, D.covered_of_rooted (finitePorts_open hp) hroot hw, hmay⟩

private theorem inputsPossible_last (c : List (Frame P)) (e : Frame P)
    {V : Type u} (R : Law P V) (v : V) :
    inputsPossible (pin R v) (plug ((c ++ [e]).map liftFrame) (inputSlot P)) ↔
      Ready (Possible R) e ∧ residual R c v := by
  have htree : plug ((c ++ [e]).map liftFrame) (inputSlot P) =
      .node (some e.op)
        (replace (fun i : P e.op => liftTree (e.rest i)) e.port
          (plug (c.map liftFrame) (inputSlot P))) := by
    rw [List.map_append, plug_append]
    rfl
  rw [htree]
  change (∀ j : P e.op, Possible (pin R v)
      (replace (fun i : P e.op => liftTree (e.rest i)) e.port
        (plug (c.map liftFrame) (inputSlot P)) j)) ↔
    Ready (Possible R) e ∧ residual R c v
  constructor
  · intro h
    constructor
    · intro j hj
      have hpos := h j
      rw [replace_other (fun i : P e.op => liftTree (e.rest i))
        (plug (c.map liftFrame) (inputSlot P)) hj] at hpos
      rcases hpos with ⟨w, hw⟩
      exact ⟨w, (builds_liftTree R v (e.rest j) w).mp hw⟩
    · have hpos := h e.port
      rw [replace_self] at hpos
      exact (possible_plug_liftFrame_inputSlot R v c).mp hpos
  · rintro ⟨hready, hres⟩ j
    by_cases hj : j = e.port
    · rw [hj, replace_self]
      exact (possible_plug_liftFrame_inputSlot R v c).mpr hres
    · rw [replace_other (fun i : P e.op => liftTree (e.rest i))
        (plug (c.map liftFrame) (inputSlot P)) hj]
      rcases hready j hj with ⟨w, hw⟩
      exact ⟨w, (builds_liftTree R v (e.rest j) w).mpr hw⟩

/-- Every single-hole prefix context `c : List (Frame P)` followed by a final
frame `e : Frame P` is realized by a single rooted, well-founded, sharing-free
open diagram `D : Diagram (OpenPorts P) N` (chosen before `R` and `x`, without
assuming `FinitePorts P`) whose non-root part `fun m => m ≠ D.root` tests
`Ready (Possible R) e ∧ Possible R (plug c x)` via `MayOn`, while the whole
diagram tests `Possible R (plug (c ++ [e]) x)` via `MayUse`. -/
theorem context_diagram_last (c : List (Frame P)) (e : Frame P) :
    ∃ (N : Type u) (D : Diagram (OpenPorts P) N),
      D.Rooted ∧ WellFounded D.Earlier ∧ D.NoSharing ∧
      ∀ (V : Type u) (R : Law P V) (x : Tree P),
        (MayOn R (Builds R x) D (fun m => m ≠ D.root) ↔
          Ready (Possible R) e ∧ Possible R (plug c x)) ∧
        (MayUse R (Builds R x) D ↔ Possible R (plug (c ++ [e]) x)) := by
  rcases nonempty_treeDiag (plug ((c ++ [e]).map liftFrame) (inputSlot P)) with ⟨T⟩
  refine ⟨T.Node, T.diag, T.rooted, T.wf, T.noSharing, fun V R x => ⟨?_, ?_⟩⟩
  · rw [possible_plug_iff_hit]
    constructor
    · rintro ⟨v, hv, hrun⟩
      have hinp : inputsPossible (pin R v) (plug ((c ++ [e]).map liftFrame) (inputSlot P)) :=
        (T.before_iff V (pin R v) v).mp hrun
      rcases (inputsPossible_last c e R v).mp hinp with ⟨hready, hres⟩
      exact ⟨hready, v, hv, hres⟩
    · rintro ⟨hready, v, hv, hres⟩
      have hinp : inputsPossible (pin R v) (plug ((c ++ [e]).map liftFrame) (inputSlot P)) :=
        (inputsPossible_last c e R v).mpr ⟨hready, hres⟩
      exact ⟨v, hv, (T.before_iff V (pin R v) v).mpr hinp⟩
  · exact treeDiag_context_mayUse_iff (c ++ [e]) T R x

end

end Intrinsic.Formation
