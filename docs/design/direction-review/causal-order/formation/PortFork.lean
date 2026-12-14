import SmallDiagram

/-!
# PortFork: Global Single-Port Necessity at Three Nodes

This module proves that universal transfer of single-hole contextual equivalence
`Equiv (Possible R)` across well-founded open-input diagrams of **at most three nodes**
(`PreservesThrough P 3`) already forces the **entire** port signature `Sigma P` to be
subsingleton whenever `Tree P` is nonempty (`one_port_of_three`).

Combining the two-node same-constructor characterization `preservesThrough_two_iff` from
`SmallDiagram` (via `PreservesThrough.mono`) with the three-node cross-constructor
obstruction proved here (`portForkLaw_separates`):

- The parametric law `portForkLaw P : Law P (Option S)` lets zero-input constructors
  produce only `none`, while each inhabited-port constructor `c` accepts inputs in
  `{none, some c}` and may produce any `some d`. Every tree in `Tree P` is possible
  (`possible_portForkLaw`), so all trees are contextually equivalent under
  `Equiv (Possible (portForkLaw P))`.
- Yet for any two distinct constructors `a ≠ b` with `i : P a` and `j : P b`, the
  three-node well-founded open-input fork diagram `portForkDiagram P a b` (one shared
  open input feeding two parallel endpoints `a` and `b`, witnessing `NodeBound _ 3`)
  separates a zero-input leaf `t` (feasible via `none`) from `.node a (fun _ => t)`
  (which only builds `some d`, forcing `d = a` and `d = b`).
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

section

variable {S : Type u}

/-! ### Part 1: Cross-Constructor Port Separation via Three-Node Fork Diagram -/

/-- Parametric local formation law on `Option S` for an arbitrary port signature `P`:
every zero-input constructor produces `none` (and only `none`), while every constructor
`c` with at least one input port accepts any input family taking values in
`{none, some c}` and may then produce any `some d`. -/
def portForkLaw (P : S → Type u) : Law P (Option S) :=
  fun c f z =>
    ((∀ _ : P c, False) ∧ z = none) ∨
    (Nonempty (P c) ∧ (∀ i : P c, f i = none ∨ f i = some c) ∧ ∃ d : S, z = some d)

/-- Under `portForkLaw P`, every formation tree `t : Tree P` can build either `none`
or any prescribed `some d`. -/
theorem builds_portForkLaw_none_or_some {P : S → Type u} (t : Tree P) (d : S) :
    Builds (portForkLaw P) t none ∨ Builds (portForkLaw P) t (some d) := by
  induction t generalizing d with
  | node c f ih =>
    by_cases hne : Nonempty (P c)
    · right
      have hchoose :
          ∀ i : P c, ∃ x : Option S,
            (x = none ∨ x = some c) ∧ Builds (portForkLaw P) (f i) x := by
        intro i
        cases ih i c with
        | inl hnone => exact ⟨none, Or.inl rfl, hnone⟩
        | inr hsome => exact ⟨some c, Or.inr rfl, hsome⟩
      rcases Classical.axiomOfChoice hchoose with ⟨g, hg⟩
      exact (builds_node (portForkLaw P) c f (some d)).mpr
        ⟨g, Or.inr ⟨hne, fun i => (hg i).1, ⟨d, rfl⟩⟩, fun i => (hg i).2⟩
    · left
      have hc : P c → False := fun i => hne ⟨i⟩
      exact (builds_empty_ports (portForkLaw P) hc f none).mpr (Or.inl ⟨hc, rfl⟩)

/-- Every formation tree in `Tree P` is possible under `portForkLaw P`. -/
theorem possible_portForkLaw {P : S → Type u} (t : Tree P) :
    Possible (portForkLaw P) t := by
  cases builds_portForkLaw_none_or_some t t.root with
  | inl h => exact ⟨none, h⟩
  | inr h => exact ⟨some t.root, h⟩

/-- Since every tree is possible under `portForkLaw P`, all trees are mutually
contextually equivalent under `Equiv (Possible (portForkLaw P))`. -/
theorem equiv_portForkLaw {P : S → Type u} (t u : Tree P) :
    Equiv (Possible (portForkLaw P)) t u :=
  fun c => ⟨fun _ => possible_portForkLaw (plug c u), fun _ => possible_portForkLaw (plug c t)⟩

/-- Every zero-input leaf builds `none` under `portForkLaw P`. -/
theorem builds_portForkLaw_leaf {P : S → Type u} (c : S) (hc : P c → False) :
    Builds (portForkLaw P) (leaf c hc) none :=
  (builds_empty_ports (portForkLaw P) hc (fun i => False.elim (hc i)) none).mpr
    (Or.inl ⟨hc, rfl⟩)

/-- Any node at a constructor `a` with at least one input port can only build a
`some d` value under `portForkLaw P`. -/
theorem builds_portForkLaw_some_of_nonempty {P : S → Type u} {a : S} (ha : Nonempty (P a))
    (f : P a → Tree P) {v : Option S} (hv : Builds (portForkLaw P) (.node a f) v) :
    ∃ d : S, v = some d := by
  rcases (builds_node (portForkLaw P) a f v).mp hv with ⟨_, hR, _⟩
  cases hR with
  | inl hzero =>
    rcases ha with ⟨i⟩
    exact False.elim (hzero.1 i)
  | inr hpos =>
    exact hpos.2.2

/-- Constructor assignment for the three-node fork diagram:
`none` is the shared open input, `some none` applies `some a`, and
`some (some _)` applies `some b`. -/
def portForkOp (a b : S) : Option (Option PUnit.{u+1}) → Option S
  | none => none
  | some none => some a
  | some (some _) => some b

/-- Prerequisite wiring for the three-node fork diagram: every input port of both
`some none` and `some (some _)` reads directly from the shared open input `none`. -/
def portForkSrc (P : S → Type u) (a b : S) :
    ∀ n : Option (Option PUnit.{u+1}),
      OpenPorts P (portForkOp a b n) → Option (Option PUnit.{u+1})
  | none, i => nomatch i
  | some none, _ => none
  | some (some _), _ => none

/-- Three-node open-input fork diagram for constructors `a, b : S`:
`none` is the shared open input, `some none` is the designated root applying `some a`,
and `some (some PUnit.unit)` is a second unrooted endpoint applying `some b`. Every
input port of both endpoints reads directly from `none`. -/
def portForkDiagram (P : S → Type u) (a b : S) :
    Diagram (OpenPorts P) (Option (Option PUnit.{u+1})) where
  root := some none
  op := portForkOp a b
  src := portForkSrc P a b

/-- For all constructors `a, b : S`, `portForkDiagram P a b` has a well-founded
prerequisite relation. -/
theorem portForkDiagram_wf (P : S → Type u) (a b : S) :
    WellFounded (portForkDiagram P a b).Earlier := by
  have haccNone : Acc (portForkDiagram P a b).Earlier none :=
    Acc.intro none fun _ h => by
      rcases h with ⟨i, _⟩
      exact nomatch i
  refine WellFounded.intro fun n => ?_
  cases n with
  | none => exact haccNone
  | some m =>
    cases m with
    | none =>
      refine Acc.intro (some none) fun k hk => ?_
      rcases hk with ⟨_, hk⟩
      have hk' : k = none := hk.symm
      rw [hk']
      exact haccNone
    | some u =>
      cases u
      refine Acc.intro (some (some PUnit.unit)) fun k hk => ?_
      rcases hk with ⟨_, hk⟩
      have hk' : k = none := hk.symm
      rw [hk']
      exact haccNone

/-- The three-node carrier of `portForkDiagram` has at most three nodes. -/
theorem portForkDiagram_bound :
    NodeBound (Option (Option PUnit.{u+1})) 3 :=
  ⟨[none, some none, some (some PUnit.unit)], Nat.le_refl 3, fun n => by
    cases n with
    | none => exact List.Mem.head [some none, some (some PUnit.unit)]
    | some m =>
      cases m with
      | none => exact List.Mem.tail none (List.Mem.head [some (some PUnit.unit)])
      | some u =>
        cases u
        exact List.Mem.tail none (List.Mem.tail (some none) (List.Mem.head []))⟩

/-- Under `portForkLaw P`, feeding `none` from a zero-input leaf `leaf c hc` into the
shared open input makes `portForkDiagram P a b` feasible whenever `P a` and `P b` are
inhabited (both endpoints can produce `some a`). -/
theorem mayUse_portForkDiagram_leaf {P : S → Type u} {a b c : S}
    (hc : P c → False) (i : P a) (j : P b) :
    MayUse (portForkLaw P) (Builds (portForkLaw P) (leaf c hc)) (portForkDiagram P a b) := by
  let g : Option (Option PUnit.{u+1}) → Option S := fun n =>
    match n with
    | none => none
    | some _ => some a
  refine ⟨none, builds_portForkLaw_leaf c hc, g, fun n => ?_⟩
  cases n with
  | none => exact rfl
  | some m =>
    cases m with
    | none => exact Or.inr ⟨⟨i⟩, fun _ => Or.inl rfl, ⟨a, rfl⟩⟩
    | some u =>
      cases u
      exact Or.inr ⟨⟨j⟩, fun _ => Or.inl rfl, ⟨a, rfl⟩⟩

private theorem eq_of_portForkLaw_const_some {P : S → Type u} {c d : S} {z : Option S}
    (i : P c) (hR : portForkLaw P c (fun _ => some d) z) : d = c := by
  cases hR with
  | inl hzero => exact False.elim (hzero.1 i)
  | inr hpos =>
    cases hpos.2.1 i with
    | inl hnone => cases hnone
    | inr hsome =>
      cases hsome
      rfl

/-- Under `portForkLaw P`, if a node `.node a f` (with `i : P a` and `j : P b`) is
feasible on `portForkDiagram P a b`, then its open-input value `some d` must satisfy
both `d = a` and `d = b`, forcing `a = b`. -/
theorem eq_of_mayUse_portForkDiagram_node {P : S → Type u} {a b : S}
    (i : P a) (j : P b) (f : P a → Tree P)
    (hmay : MayUse (portForkLaw P) (Builds (portForkLaw P) (.node a f))
      (portForkDiagram P a b)) :
    a = b := by
  rcases hmay with ⟨v, hv, g, hrun⟩
  rcases builds_portForkLaw_some_of_nonempty ⟨i⟩ f hv with ⟨d, rfl⟩
  have hnone : g none = some d := hrun none
  have ha : portForkLaw P a (fun _ => g none) (g (some none)) := hrun (some none)
  have hb : portForkLaw P b (fun _ => g none) (g (some (some PUnit.unit))) :=
    hrun (some (some PUnit.unit))
  rw [hnone] at ha hb
  exact (eq_of_portForkLaw_const_some i ha).symm.trans (eq_of_portForkLaw_const_some j hb)

/-- Parametric separation witness for any two distinct constructors `a ≠ b` that each
carry at least one input port (`i : P a`, `j : P b`): under `portForkLaw P : Law P (Option S)`,
every formation tree in `Tree P` is possible (hence all trees are contextually equivalent
under `Equiv (Possible (portForkLaw P))`), yet two trees `t, u : Tree P` are separated by
the three-node well-founded open-input diagram `portForkDiagram P a b`: `MayUse`
holds for `t` and fails for `u`. -/
theorem portForkLaw_separates {P : S → Type u}
    (hne : Nonempty (Tree P)) {a b : S} (i : P a) (j : P b) (hab : a ≠ b) :
    (∀ x : Tree P, Possible (portForkLaw P) x) ∧
    WellFounded (portForkDiagram P a b).Earlier ∧
    NodeBound (Option (Option PUnit.{u+1})) 3 ∧
    ∃ t u : Tree P,
      Equiv (Possible (portForkLaw P)) t u ∧
      MayUse (portForkLaw P) (Builds (portForkLaw P) t) (portForkDiagram P a b) ∧
      ¬ MayUse (portForkLaw P) (Builds (portForkLaw P) u) (portForkDiagram P a b) := by
  rcases exists_leaf hne with ⟨c, hc⟩
  let t : Tree P := leaf c hc
  let u : Tree P := .node a (fun _ => t)
  exact ⟨possible_portForkLaw,
    portForkDiagram_wf P a b,
    portForkDiagram_bound,
    t, u,
    equiv_portForkLaw t u,
    mayUse_portForkDiagram_leaf hc i j,
    fun hmay => hab (eq_of_mayUse_portForkDiagram_node i j (fun _ => t) hmay)⟩

end

/-! ### Part 2: Global Single-Port Necessity -/

/-- Necessity at three nodes: if `Equiv (Possible R)` transfers `MayUse` across all
well-founded open-input diagrams of at most three nodes (`PreservesThrough P 3`) and
`Tree P` is nonempty, then the entire signature `Sigma P` has at most one port across
all constructors combined. -/
theorem one_port_of_three {S : Type u} (P : S → Type u)
    (hall : PreservesThrough P 3) (hne : Nonempty (Tree P)) : ∀ i j : Sigma P, i = j := by
  have hsub : ∀ a (p q : P a), p = q :=
    (preservesThrough_two_iff P).mp (hall.mono (by decide : 2 ≤ 3)) hne
  intro x y
  rcases x with ⟨a, i⟩
  rcases y with ⟨b, j⟩
  have hab : a = b := Classical.byContradiction fun hne_ab => by
    rcases portForkLaw_separates hne i j hne_ab with
      ⟨_, hwf, hbound, t, u, heq, hmayT, hnotMayU⟩
    exact hnotMayU
      (hall (Option S) (portForkLaw P) t u heq (Option (Option PUnit.{u+1}))
        (portForkDiagram P a b) hwf hbound hmayT)
  cases hab
  have hij : i = j := hsub a i j
  cases hij
  rfl

end Intrinsic.Formation
