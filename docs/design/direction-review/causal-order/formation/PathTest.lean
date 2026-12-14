import SharedSubstitution

/-!
# PathTest: Removing `FinitePorts` via All-Trees-Possible Path Extensions

This module shows that for any well-founded open-input diagram
`E : Diagram (OpenPorts P) N` — without assuming `FinitePorts`, `Total`,
`Rooted`, finiteness of `N`, or `Compositional` — if replacing `x` by `y`
preserves `MayUse` for every local law `Q` under which all trees are possible
(`∀ t, Possible Q t`), then the same `MayUse` implication holds for every
determinate law `R` with `Equiv (Possible R) x y` (`determinate_of_all_trees`).

Two structural features are essential to `pathExtension R`:
- **All-trees-possible does not imply `Total`:** every tree builds `.inr q` for
  every address `q : Addr P` (`builds_pathExtension_inr`,
  `possible_pathExtension`), yet `pathExtension R` need not be total — inputs mixing
  `.inl` and `.inr` or carrying incompatible child addresses admit no output.
  Unlike a total law (where `MayUse` collapses to non-emptiness), an
  all-trees-possible law can still enforce sharp wiring constraints on `E`.
- **Single shared open-input value:** `MayUse` pins *every* `none` slot of `E`
  to one common value `z` built by `y`. Along any `.inr`-valued run of
  `pin (pathExtension R) z`, every path down to an open slot where `graft x` and
  `graft y` differ extends the node's address by the traversed constructor-port
  steps and must match that single pinned `z`. Comparing suffixes against `z`
  forces at most one child port of any `.inr`-valued node to differ between
  `graft x` and `graft y`, so single-hole equivalence lifts via
  `equiv_node_of_finite_diff` without `FinitePorts` or `Compositional`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S V N : Type u} {P : S → Type u}

/-- Extend `R : Law P V` with a root-downward address channel `Addr P`:
`.inl` reproduces `R` strictly on `.inl` inputs, while `.inr q` requires each
child port `i` of constructor `a` to carry `q ++ [⟨a, i⟩]`. Every tree is
possible under `pathExtension R`, even though the law need not be `Total`. -/
def pathExtension (R : Law P V) : Law P (Sum V (Addr P))
  | a, g, .inl v => ∃ f : P a → V, g = (fun i => .inl (f i)) ∧ R a f v
  | a, g, .inr q => ∀ i, g i = .inr (q ++ [⟨a, i⟩])

theorem builds_pathExtension_inr (R : Law P V) (t : Tree P) (q : Addr P) :
    Builds (pathExtension R) t (.inr q) := by
  induction t generalizing q with
  | node a f ih =>
    rw [builds_node]
    exact ⟨fun i => .inr (q ++ [⟨a, i⟩]), fun _ => rfl, fun i => ih i (q ++ [⟨a, i⟩])⟩

theorem possible_pathExtension (R : Law P V) (t : Tree P) :
    Possible (pathExtension R) t :=
  ⟨.inr [], builds_pathExtension_inr R t []⟩

theorem builds_pathExtension_inl (R : Law P V) (t : Tree P) (v : V) :
    Builds (pathExtension R) t (.inl v) ↔ Builds R t v := by
  induction t generalizing v with
  | node a f ih =>
    rw [builds_node, builds_node]
    constructor
    · rintro ⟨g, ⟨k, rfl, hR⟩, hkids⟩
      exact ⟨k, hR, fun i => (ih i (k i)).mp (hkids i)⟩
    · rintro ⟨k, hR, hkids⟩
      exact ⟨fun i => .inl (k i), ⟨k, rfl, hR⟩, fun i => (ih i (k i)).mpr (hkids i)⟩

private theorem pin_pathExtension_inl {R : Law P V} {v : V}
    {a : Option S} {g : OpenPorts P a → V} {w : V}
    (h : pin R v a g w) :
    pin (pathExtension R) (.inl v) a (fun i => .inl (g i)) (.inl w) := by
  cases a with
  | none =>
    change w = v at h
    rw [h]
    rfl
  | some a =>
    exact ⟨g, rfl, h⟩

theorem mayUse_pathExtension_of_mayUse {R : Law P V} {x : Tree P}
    {E : Diagram (OpenPorts P) N} (h : MayUse R (Builds R x) E) :
    MayUse (pathExtension R) (Builds (pathExtension R) x) E := by
  rcases h with ⟨v, hv, f, hf⟩
  exact ⟨.inl v, (builds_pathExtension_inl R x v).mpr hv,
    fun n => .inl (f n), fun n => pin_pathExtension_inl (hf n)⟩

private theorem builds_pin_pathExtension_spec {R : Law P V} {x y : Tree P}
    (heq : Equiv (Possible R) x y) {z : Sum V (Addr P)}
    (hz : Builds (pathExtension R) y z) (s : Tree (OpenPorts P)) (w : Sum V (Addr P))
    (h : Builds (pin (pathExtension R) z) s w) :
    (∀ v, w = .inl v → Builds R (graft y s) v) ∧
      (∀ q, w = .inr q →
        Equiv (Possible R) (graft x s) (graft y s) ∧
          (graft x s ≠ graft y s → ∃ r : Addr P, z = .inr (q ++ r))) := by
  induction s generalizing w with
  | node a f ih =>
    cases a with
    | none =>
      rw [builds_node] at h
      rcases h with ⟨_, hwz, _⟩
      change w = z at hwz
      rw [graft_none, graft_none]
      constructor
      · rintro v rfl
        rw [← hwz] at hz
        exact (builds_pathExtension_inl R y v).mp hz
      · rintro q rfl
        refine ⟨heq, fun _ => ⟨[], ?_⟩⟩
        rw [List.append_nil]
        exact hwz.symm
    | some a =>
      rw [builds_node] at h
      rcases h with ⟨g, hR, hkids⟩
      rw [graft_some, graft_some]
      constructor
      · rintro v rfl
        change ∃ k : P a → V, g = (fun i => .inl (k i)) ∧ R a k v at hR
        rcases hR with ⟨k, rfl, hRk⟩
        rw [builds_node]
        exact ⟨k, hRk, fun i => (ih i (.inl (k i)) (hkids i)).1 (k i) rfl⟩
      · rintro q rfl
        change ∀ i : P a, g i = .inr (q ++ [⟨a, i⟩]) at hR
        have hih : ∀ i : P a,
            Equiv (Possible R) (graft x (f i)) (graft y (f i)) ∧
              (graft x (f i) ≠ graft y (f i) →
                ∃ r : Addr P, z = .inr ((q ++ [⟨a, i⟩]) ++ r)) := by
          intro i
          have hb := hkids i
          rw [hR i] at hb
          exact (ih i (.inr (q ++ [⟨a, i⟩])) hb).2 (q ++ [⟨a, i⟩]) rfl
        have huniq : ∀ i j : P a,
            graft x (f i) ≠ graft y (f i) → graft x (f j) ≠ graft y (f j) → i = j := by
          intro i j hi hj
          rcases (hih i).2 hi with ⟨ri, hzi⟩
          rcases (hih j).2 hj with ⟨rj, hzj⟩
          have h1 : (q ++ [⟨a, i⟩]) ++ ri = (q ++ [⟨a, j⟩]) ++ rj :=
            Sum.inr.inj (hzi.symm.trans hzj)
          rw [List.append_assoc, List.append_assoc] at h1
          have h2 : (⟨a, i⟩ : Sigma P) :: ri = ⟨a, j⟩ :: rj :=
            List.append_cancel_left h1
          have h3 : (⟨a, i⟩ : Sigma P) = ⟨a, j⟩ := (List.cons.inj h2).1
          exact eq_of_heq (Sigma.mk.inj h3).2
        constructor
        · refine equiv_node_of_finite_diff ?_ (fun i => (hih i).1)
          by_cases hex : ∃ j : P a, graft x (f j) ≠ graft y (f j)
          · rcases hex with ⟨j, hj⟩
            refine ⟨[j], fun i hi => Classical.byContradiction fun hne => hi ?_⟩
            rw [huniq i j hne hj]
            exact List.Mem.head []
          · exact ⟨[], fun i _ => Classical.byContradiction fun hne => hex ⟨i, hne⟩⟩
        · intro hne
          have hex : ∃ j : P a, graft x (f j) ≠ graft y (f j) :=
            Classical.byContradiction fun hno =>
              hne (congrArg (Tree.node a) (funext fun j =>
                Classical.byContradiction fun hnej => hno ⟨j, hnej⟩))
          rcases hex with ⟨j, hj⟩
          rcases (hih j).2 hj with ⟨r, hzr⟩
          refine ⟨⟨a, j⟩ :: r, ?_⟩
          rw [List.append_assoc] at hzr
          exact hzr

/-- On any well-founded open-input diagram `E` (without `FinitePorts`, `Total`,
`Rooted`, finite nodes, or `Compositional`), if replacing `x` by `y` preserves
`MayUse` for every local law making all trees possible, then it also preserves
`MayUse` for every determinate law `R` under which `x` and `y` are single-hole
equivalent. -/
theorem determinate_of_all_trees (E : Diagram (OpenPorts P) N) (hw : WellFounded E.Earlier) (x y : Tree P)
    (hall : ∀ (C : Type u) (Q : Law P C), (∀ t, Possible Q t) → MayUse Q (Builds Q x) E → MayUse Q (Builds Q y) E)
    (R : Law P V) (hd : Determinate R) (heq : Equiv (Possible R) x y) :
    MayUse R (Builds R x) E → MayUse R (Builds R y) E := by
  intro hmx
  rcases E.unfolds_iff.mpr hw with ⟨s, hs⟩
  rcases hall (Sum V (Addr P)) (pathExtension R) (possible_pathExtension R)
      (mayUse_pathExtension_of_mayUse hmx) with ⟨z, hz, g, hg⟩
  obtain ⟨vx, hvx, hfx⟩ := hmx
  rcases (equiv_now heq).mp ⟨vx, hvx⟩ with ⟨vy, hvy⟩
  have hall_x : ∀ n, Possible (pin R vx) (s n) :=
    (mayUse_builds_iff_all_possible E hs hd hvx).mp ⟨vx, hvx, hfx⟩
  refine (mayUse_builds_iff_all_possible E hs hd hvy).mpr fun n => ?_
  refine (possible_pin_iff_possible_graft hd hvy (s n)).mpr ?_
  have hgx : Possible R (graft x (s n)) :=
    (possible_pin_iff_possible_graft hd hvx (s n)).mp (hall_x n)
  have hspec := builds_pin_pathExtension_spec heq hz (s n) (g n) (E.runs_builds hs hg n)
  exact match hgn : g n with
    | .inl v => ⟨v, hspec.1 v hgn⟩
    | .inr q => (equiv_now (hspec.2 q hgn).1).mp hgx

end Intrinsic.Formation
