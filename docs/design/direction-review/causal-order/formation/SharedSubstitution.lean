import Transfer
import Reuse

/-!
# SharedSubstitution: Bridging Shared Well-Founded Diagrams and Single-Hole Equivalence

This module connects shared open-input replacement (`MayUse` and `Relabels` over
arbitrary well-founded diagrams `Diagram (OpenPorts P) N`, without requiring a
single root or finite branching) back to single-source fan-out reuse (`Reuse`)
and single-hole contextual equivalence (`Equiv (Possible R)`).

Main results:
- **Shared transfer dominates single-hole needs (`need_open`,
  `supportsAtLeast_of_relabels`):** every intrinsic requirement `Need R Q` is
  realized directly by an open-input path context `c : List (Frame (OpenPorts P))`
  using `inputSlot P` at each unused focal slot (requiring no closed witness tree
  in `Tree P`), so `Relabels R v w` implies `SupportsAtLeast R v w` without
  determinacy, finiteness, or closed-tree inhabitation assumptions.
- **Unconditional forward bridge (`joint_imp_of_mayUse_imp`,
  `joint_branches_imp_of_mayUse_imp`, `equiv_of_mayUse_iff`):** one-way `MayUse`
  replacement across all well-founded open-input diagrams transfers joint
  feasibility across arbitrary families of independent downstream requirements,
  and two-way `MayUse` agreement for `Builds R t` and `Builds R u` implies
  `Equiv (Possible R) t u` for arbitrary laws `R` and port types `P`.
- **Converse boundary (`equiv_iff_mayUse_of_determinate_compositional`,
  `equiv_iff_mayUse_of_determinate_finitePorts`):** when `R` is determinate and
  `Compositional (Possible R)` holds (in particular under `FinitePorts P`),
  grafting `t` into all open slots of each node's unfolding shows that
  `Equiv (Possible R) t u` coincides with `MayUse` agreement across all
  well-founded open-input diagrams (including when both trees are impossible).
  Neither hypothesis is dropped: non-determinate laws or non-compositional
  infinite-port laws can separate shared diagrams from single-hole equivalence.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

section

variable {S : Type u} {P : S → Type u} {V : Type u}

/-! ### Part 1: Lifting Single-Hole Contexts and `Relabels → SupportsAtLeast` -/

/-- The open-input leaf tree representing one reference to the shared input slot. -/
def inputSlot (P : S → Type u) : Tree (OpenPorts P) :=
  .node none (fun i => nomatch i)

@[simp] theorem builds_inputSlot (R : Law P V) (v x : V) :
    Builds (pin R v) (inputSlot P) x ↔ x = v := by
  rw [inputSlot, builds_node]
  constructor
  · rintro ⟨_, hx, _⟩
    exact hx
  · rintro rfl
    exact ⟨(fun i => nomatch i), rfl, (fun i => nomatch i)⟩

/-- Embed a closed formation tree over `P` into `OpenPorts P` without open slots. -/
def liftTree : Tree P → Tree (OpenPorts P)
  | .node a f => .node (some a) (fun i => liftTree (f i))

theorem builds_liftTree (R : Law P V) (v : V) (t : Tree P) (x : V) :
    Builds (pin R v) (liftTree t) x ↔ Builds R t x := by
  induction t generalizing x with
  | node a f ih =>
    rw [liftTree, builds_node, builds_node]
    constructor
    · rintro ⟨g, hR, hkids⟩
      exact ⟨g, hR, fun i => (ih i (g i)).mp (hkids i)⟩
    · rintro ⟨g, hR, hkids⟩
      exact ⟨g, hR, fun i => (ih i (g i)).mpr (hkids i)⟩

/-- Lift a single-hole path frame over `P` to `OpenPorts P` by lifting every
sibling subtree while preserving the constructor and focal port. -/
def liftFrame (e : Frame P) : Frame (OpenPorts P) where
  op := some e.op
  port := e.port
  rest := fun i => liftTree (e.rest i)

theorem residual_map_liftFrame (R : Law P V) (v : V) (c : List (Frame P)) :
    residual (pin R v) (c.map liftFrame) = residual R c := by
  induction c with
  | nil => rfl
  | cons e c ih =>
    funext x
    apply propext
    change NeedsAt (pin R v) (some e.op) e.port
        (fun i => Builds (pin R v) (liftTree (e.rest i)))
        (residual (pin R v) (c.map liftFrame)) x ↔
      NeedsAt R e.op e.port (fun i => Builds R (e.rest i)) (residual R c) x
    rw [ih]
    constructor
    · rintro ⟨f, w, hfk, hR, hres, hrest⟩
      exact ⟨f, w, hfk, hR, hres, fun i hi => (builds_liftTree R v (e.rest i) (f i)).mp (hrest i hi)⟩
    · rintro ⟨f, w, hfk, hR, hres, hrest⟩
      exact ⟨f, w, hfk, hR, hres, fun i hi => (builds_liftTree R v (e.rest i) (f i)).mpr (hrest i hi)⟩

theorem possible_plug_liftFrame_inputSlot (R : Law P V) (v : V) (c : List (Frame P)) :
    Possible (pin R v) (plug (c.map liftFrame) (inputSlot P)) ↔ residual R c v := by
  rw [possible_plug_iff_hit, residual_map_liftFrame]
  constructor
  · rintro ⟨x, hx, hres⟩
    have hxv : x = v := (builds_inputSlot R v x).mp hx
    rw [← hxv]
    exact hres
  · intro hres
    exact ⟨v, (builds_inputSlot R v v).mpr rfl, hres⟩

/-- Every intrinsic requirement `Need R Q` is realized as the residual of a single
open-input path context `c : List (Frame (OpenPorts P))` uniformly across all
pinned source values `v : V`, using `inputSlot P` in each unused focal slot so
that no closed witness tree in `Tree P` is required. -/
theorem need_open {R : Law P V} {Q : V → Prop} (h : Need R Q) :
    ∃ c : List (Frame (OpenPorts P)), ∀ v : V, Q = residual (pin R v) c := by
  induction h with
  | top =>
    exact ⟨[], fun _ => rfl⟩
  | @pull a k B Q' hB _ ih =>
    rcases ih with ⟨c, hc⟩
    have hchoose :
        ∀ i : P a, ∃ tree : Tree (OpenPorts P),
          i ≠ k → ∀ v x : V, B i x ↔ Builds (pin R v) tree x := by
      intro i
      by_cases hik : i = k
      · exact ⟨inputSlot P, fun hne => False.elim (hne hik)⟩
      · rcases (offer_iff R (B i)).mp (hB i hik) with ⟨tree, _, hEq⟩
        refine ⟨liftTree tree, fun _ v x => ?_⟩
        rw [hEq]
        exact (builds_liftTree R v tree x).symm
    rcases Classical.axiomOfChoice hchoose with ⟨rest, hrest⟩
    let e : Frame (OpenPorts P) := { op := some a, port := k, rest := rest }
    refine ⟨e :: c, fun v => ?_⟩
    funext x
    apply propext
    change NeedsAt R a k B Q' x ↔
      NeedsAt (pin R v) (some a) k (fun i => Builds (pin R v) (rest i)) (residual (pin R v) c) x
    rw [← hc v]
    constructor
    · rintro ⟨f, w, hfk, hR, hQw, hBi⟩
      exact ⟨f, w, hfk, hR, hQw, fun i hik => (hrest i hik v (f i)).mp (hBi i hik)⟩
    · rintro ⟨f, w, hfk, hR, hQw, hBi⟩
      exact ⟨f, w, hfk, hR, hQw, fun i hik => (hrest i hik v (f i)).mpr (hBi i hik)⟩

/-- Transfer across all well-founded open-input diagrams (`Relabels R v w`)
implies dominance across all single-hole continuation requirements
(`SupportsAtLeast R v w`), without requiring any closed tree in `Tree P`. -/
theorem supportsAtLeast_of_relabels (R : Law P V) {v w : V}
    (h : Relabels R v w) : SupportsAtLeast R v w := by
  intro Q hNeed hQv
  rcases need_open hNeed with ⟨c, hc⟩
  have hiff : ∀ u : V, Possible (pin R u) (plug c (inputSlot P)) ↔ Q u := by
    intro u
    rw [possible_plug_iff_hit, ← hc u]
    constructor
    · rintro ⟨x, hx, hQx⟩
      have hxu : x = u := (builds_inputSlot R u x).mp hx
      rw [← hxu]
      exact hQx
    · intro hQu
      exact ⟨u, (builds_inputSlot R u u).mpr rfl, hQu⟩
  have hv : Possible (pin R v) (plug c (inputSlot P)) := (hiff v).mpr hQv
  have hcat : (catalogue (Allows R v)).Feasible (pin R w) := h
  have hw : Possible (pin R w) (plug c (inputSlot P)) :=
    possible_of_catalogue hcat hv
  exact (hiff w).mp hw

/-! ### Part 2: From Shared `MayUse` to Independent Fan-Out Reuse and `Equiv` -/

/-- One-way shared-diagram replacement (`MayUse R X D → MayUse R Y D` across all
well-founded open-input diagrams) transfers joint feasibility over every family
`F` of independent downstream `Need R` requirements, with no determinacy,
finiteness, or closed-tree inhabitation assumptions. -/
theorem joint_imp_of_mayUse_imp (R : Law P V) (X Y : V → Prop)
    (h : ∀ (N : Type u) (D : Diagram (OpenPorts P) N), WellFounded D.Earlier →
      MayUse R X D → MayUse R Y D) :
    ∀ F : (V → Prop) → Prop, (∀ Q, F Q → Need R Q) → Joint X F → Joint Y F := by
  refine (joint_imp_iff_supportsAtLeast R X Y).mpr ?_
  intro v hvX
  rcases (mayUse_imp_iff R X Y).mp h v hvX with ⟨w, hwY, hrel⟩
  exact ⟨w, hwY, supportsAtLeast_of_relabels R hrel⟩

/-- Actual-branch form of `joint_imp_of_mayUse_imp` for trees `t` and `u`:
one-way shared-diagram replacement transfers joint feasibility over arbitrary
families of independent feasible downstream contexts. -/
theorem joint_branches_imp_of_mayUse_imp (R : Law P V) (t u : Tree P)
    (h : ∀ (N : Type u) (D : Diagram (OpenPorts P) N), WellFounded D.Earlier →
      MayUse R (Builds R t) D → MayUse R (Builds R u) D) :
    ∀ C : List (Frame P) → Prop, (∀ c, C c → Uses (Possible R) c) →
      (∃ v, Builds R t v ∧ ∀ c, C c → residual R c v) →
      ∃ w, Builds R u w ∧ ∀ c, C c → residual R c w :=
  (joint_branches_trees_imp_iff_joint R t u).mpr
    (joint_imp_of_mayUse_imp R (Builds R t) (Builds R u) h)

/-- Two-way `MayUse` agreement of `Builds R t` and `Builds R u` across all
well-founded open-input diagrams implies single-hole contextual equivalence
`Equiv (Possible R) t u`, for arbitrary laws `R` and port types `P`. -/
theorem equiv_of_mayUse_iff (R : Law P V) {t u : Tree P}
    (h : ∀ (N : Type u) (D : Diagram (OpenPorts P) N), WellFounded D.Earlier →
      (MayUse R (Builds R t) D ↔ MayUse R (Builds R u) D)) :
    Equiv (Possible R) t u := by
  refine equiv_of_joint_iff R t u fun F hF => ?_
  exact ⟨joint_imp_of_mayUse_imp R (Builds R t) (Builds R u) (fun N D hw => (h N D hw).mp) F hF,
    joint_imp_of_mayUse_imp R (Builds R u) (Builds R t) (fun N D hw => (h N D hw).mpr) F hF⟩

/-! ### Part 3: Converse Under Determinacy and Compositionality -/

/-- Simultaneously replace every open-input slot in a tree over `OpenPorts P`
with the closed tree `t : Tree P`. -/
noncomputable def graft (t : Tree P) (s : Tree (OpenPorts P)) : Tree P :=
  Tree.rec (motive := fun _ : Tree (OpenPorts P) => Tree P)
    (fun a _ (ih : OpenPorts P a → Tree P) =>
      match a, ih with
      | none, _ => t
      | some a, ih => .node a ih)
    s

@[simp] theorem graft_none (t : Tree P) (f : OpenPorts P none → Tree (OpenPorts P)) :
    graft t (.node none f) = t := rfl

@[simp] theorem graft_some (t : Tree P) (a : S)
    (f : OpenPorts P (some a) → Tree (OpenPorts P)) :
    graft t (.node (some a) f) = .node a (fun i => graft t (f i)) := rfl

/-- Under a determinate law `R`, pinning the open input to the value `v` built
by `t` builds the exact same values on `s` as grafting `t` into every open slot
of `s`. -/
theorem builds_pin_iff_builds_graft {R : Law P V} (hd : Determinate R)
    {t : Tree P} {v : V} (ht : Builds R t v) (s : Tree (OpenPorts P)) (z : V) :
    Builds (pin R v) s z ↔ Builds R (graft t s) z := by
  induction s generalizing z with
  | node a f ih =>
    cases a with
    | none =>
      rw [graft_none, builds_node]
      constructor
      · rintro ⟨_, hzv, _⟩
        have hz : z = v := hzv
        rw [hz]
        exact ht
      · intro htz
        have hzv : z = v := builds_unique hd htz ht
        exact ⟨(fun i => nomatch i), hzv, (fun i => nomatch i)⟩
    | some a =>
      rw [graft_some, builds_node, builds_node]
      constructor
      · rintro ⟨g, hR, hkids⟩
        exact ⟨g, hR, fun i => (ih i (g i)).mp (hkids i)⟩
      · rintro ⟨g, hR, hkids⟩
        exact ⟨g, hR, fun i => (ih i (g i)).mpr (hkids i)⟩

theorem possible_pin_iff_possible_graft {R : Law P V} (hd : Determinate R)
    {t : Tree P} {v : V} (ht : Builds R t v) (s : Tree (OpenPorts P)) :
    Possible (pin R v) s ↔ Possible R (graft t s) :=
  ⟨fun ⟨z, hz⟩ => ⟨z, (builds_pin_iff_builds_graft hd ht s z).mp hz⟩,
   fun ⟨z, hz⟩ => ⟨z, (builds_pin_iff_builds_graft hd ht s z).mpr hz⟩⟩

/-- Under a compositional predicate `L`, contextually equivalent trees remain
equivalent after simultaneous substitution into every open slot of `s`. -/
theorem equiv_graft {L : Tree P → Prop} (hC : Compositional L)
    {t u : Tree P} (heq : Equiv L t u) (s : Tree (OpenPorts P)) :
    Equiv L (graft t s) (graft u s) := by
  induction s with
  | node a f ih =>
    cases a with
    | none =>
      rw [graft_none, graft_none]
      exact heq
    | some a =>
      rw [graft_some, graft_some]
      exact hC a (fun i => graft t (f i)) (fun i => graft u (f i)) ih

/-- Under a determinate law `R` with `Compositional (Possible R)`, contextual
equivalence preserves `MayUse` on every well-founded open-input diagram `D`
(without requiring `D` to be rooted, and including when `t` and `u` are both
impossible). -/
theorem mayUse_imp_of_equiv {R : Law P V} (hd : Determinate R)
    (hC : Compositional (Possible R)) {t u : Tree P} (heq : Equiv (Possible R) t u)
    {N : Type u} (D : Diagram (OpenPorts P) N) (hw : WellFounded D.Earlier) :
    MayUse R (Builds R t) D → MayUse R (Builds R u) D := by
  rintro ⟨v, hv, hfeas⟩
  rcases (equiv_now heq).mp ⟨v, hv⟩ with ⟨w, hw_u⟩
  rcases D.unfolds_iff.mpr hw with ⟨s, hs⟩
  have hall_v : ∀ n, Possible (pin R v) (s n) :=
    (feasible_iff_all_possible D hs (pin_determinate hd v)).mp hfeas
  refine ⟨w, hw_u, (feasible_iff_all_possible D hs (pin_determinate hd w)).mpr fun n => ?_⟩
  have hgt : Possible R (graft t (s n)) :=
    (possible_pin_iff_possible_graft hd hv (s n)).mp (hall_v n)
  have hgu : Possible R (graft u (s n)) :=
    (equiv_now (equiv_graft hC heq (s n))).mp hgt
  exact (possible_pin_iff_possible_graft hd hw_u (s n)).mpr hgu

/-- Main characterization: under a determinate law `R` whose single-hole
equivalence is compositional, single-hole contextual equivalence
`Equiv (Possible R) t u` coincides with `MayUse` equivalence across all
well-founded open-input diagrams (allowing multiple terminals and arbitrary
sharing, and covering impossible trees as well). -/
theorem equiv_iff_mayUse_of_determinate_compositional {R : Law P V}
    (hd : Determinate R) (hC : Compositional (Possible R)) (t u : Tree P) :
    Equiv (Possible R) t u ↔
      ∀ (N : Type u) (D : Diagram (OpenPorts P) N), WellFounded D.Earlier →
        (MayUse R (Builds R t) D ↔ MayUse R (Builds R u) D) := by
  constructor
  · intro heq N D hw
    exact ⟨mayUse_imp_of_equiv hd hC heq D hw,
      mayUse_imp_of_equiv hd hC ((equiv_eqv (Possible R)).symm heq) D hw⟩
  · exact equiv_of_mayUse_iff R

/-- Finite-port corollary: when `R` is determinate and every constructor has
finitely many ports, single-hole contextual equivalence coincides with `MayUse`
equivalence across all well-founded open-input diagrams. -/
theorem equiv_iff_mayUse_of_determinate_finitePorts {R : Law P V}
    (hd : Determinate R) (hf : FinitePorts P) (t u : Tree P) :
    Equiv (Possible R) t u ↔
      ∀ (N : Type u) (D : Diagram (OpenPorts P) N), WellFounded D.Earlier →
        (MayUse R (Builds R t) D ↔ MayUse R (Builds R u) D) :=
  equiv_iff_mayUse_of_determinate_compositional hd (compositional_of_finitePorts hf) t u

end

end Intrinsic.Formation
