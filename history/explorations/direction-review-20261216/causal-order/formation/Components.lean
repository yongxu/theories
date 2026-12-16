import Network

/-!
# Components: Disjoint Families of Formation Laws

Given a family of formation laws `R : ∀ i : I, Law P (V i)` over disjoint
carriers `V i`, `components R : Law P (Sigma V)` combines them into a single
law in which every local formation step stays strictly within one component `i`.

- `builds_components` and `possible_components` show that bottom-up tree
  realizability and possibility under `components R` decompose componentwise.
- `Diagram.feasible_components` shows that on any rooted formation diagram
  (without assuming acyclicity, finiteness, or nonemptiness of `I` or `V i`),
  a global run cannot switch components mid-diagram: feasibility under
  `components R` holds if and only if some single component `R i` is feasible.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S : Type u} {P : S → Type u} {N I : Type u} {V : I → Type u}

/-- Disjoint union of a family of formation laws `R i`: each local step requires
the output and all port inputs to reside in the same component `i` and satisfy `R i`. -/
def components (R : ∀ i, Law P (V i)) : Law P (Sigma V) :=
  fun a g v => ∃ (i : I) (f : P a → V i) (x : V i),
    v = ⟨i, x⟩ ∧ g = (fun j => ⟨i, f j⟩) ∧ R i a f x

private theorem components_iff (R : ∀ i, Law P (V i)) (a : S) (g : P a → Sigma V)
    (i : I) (x : V i) :
    components R a g ⟨i, x⟩ ↔ ∃ f : P a → V i, g = (fun j => ⟨i, f j⟩) ∧ R i a f x := by
  constructor
  · have h : ∀ v : Sigma V, components R a g v →
        ∃ f : P a → V v.fst, g = (fun j => ⟨v.fst, f j⟩) ∧ R v.fst a f v.snd := by
      rintro v ⟨i', f, x', rfl, hg, hR⟩
      exact ⟨f, hg, hR⟩
    exact h ⟨i, x⟩
  · rintro ⟨f, hg, hR⟩
    exact ⟨i, f, x, rfl, hg, hR⟩

/-- Building a tagged value `⟨i, x⟩` under `components R` is equivalent to
building `x` within component `R i`. -/
theorem builds_components (R : ∀ i, Law P (V i)) (t : Tree P) (i : I) (x : V i) :
    Builds (components R) t ⟨i, x⟩ ↔ Builds (R i) t x := by
  induction t generalizing x with
  | node a kids ih =>
    rw [builds_node, builds_node]
    constructor
    · rintro ⟨g, hcomp, hkids⟩
      rcases (components_iff R a g i x).mp hcomp with ⟨f, rfl, hR⟩
      exact ⟨f, hR, fun j => (ih j (f j)).mp (hkids j)⟩
    · rintro ⟨f, hR, hkids⟩
      exact ⟨fun j => ⟨i, f j⟩, ⟨i, f, x, rfl, rfl, hR⟩,
        fun j => (ih j (f j)).mpr (hkids j)⟩

/-- A formation tree is possible under `components R` if and only if it is
possible in some component `R i`. -/
theorem possible_components (R : ∀ i, Law P (V i)) (t : Tree P) :
    Possible (components R) t ↔ ∃ i, Possible (R i) t := by
  constructor
  · rintro ⟨⟨i, x⟩, h⟩
    exact ⟨i, x, (builds_components R t i x).mp h⟩
  · rintro ⟨i, x, h⟩
    exact ⟨⟨i, x⟩, (builds_components R t i x).mpr h⟩

/-- On a rooted diagram (possibly cyclic or infinite, with arbitrary index and
port types), a run of `components R` cannot cross between components: feasibility
under `components R` holds if and only if some single component `R i` is feasible. -/
theorem Diagram.feasible_components (D : Diagram P N) (hroot : D.Rooted)
    (R : ∀ i, Law P (V i)) :
    D.Feasible (components R) ↔ ∃ i, D.Feasible (R i) := by
  constructor
  · rintro ⟨w, hw⟩
    let i : I := (w D.root).fst
    have hcomp : ∀ {n : N} {p : Addr P}, D.At n p → ∃ y : V i, w n = ⟨i, y⟩ := by
      intro n p hat
      induction hat with
      | root =>
        exact ⟨(w D.root).snd, rfl⟩
      | @down m _ _ j ih =>
        rcases ih with ⟨y, hy⟩
        have hm : components R (D.op m) (fun k => w (D.src m k)) ⟨i, y⟩ := by
          rw [← hy]
          exact hw m
        rcases (components_iff R (D.op m) (fun k => w (D.src m k)) i y).mp hm with ⟨f, hf, _⟩
        exact ⟨f j, congrFun hf j⟩
    have hex : ∀ n : N, ∃ y : V i, w n = ⟨i, y⟩ := fun n =>
      let ⟨_, hp⟩ := hroot n
      hcomp hp
    rcases Classical.axiomOfChoice hex with ⟨u, hu⟩
    refine ⟨i, u, fun n => ?_⟩
    have hn : components R (D.op n) (fun j => w (D.src n j)) ⟨i, u n⟩ := by
      rw [← hu n]
      exact hw n
    rcases (components_iff R (D.op n) (fun j => w (D.src n j)) i (u n)).mp hn with ⟨f, hf, hR⟩
    have hfu : f = fun j => u (D.src n j) := by
      funext j
      have hj : (⟨i, f j⟩ : Sigma V) = ⟨i, u (D.src n j)⟩ :=
        (congrFun hf j).symm.trans (hu (D.src n j))
      exact eq_of_heq (Sigma.mk.inj hj).2
    rw [hfu] at hR
    exact hR
  · rintro ⟨i, u, hu⟩
    exact ⟨fun n => ⟨i, u n⟩, fun n => ⟨i, fun j => u (D.src n j), u n, rfl, rfl, hu n⟩⟩

end Intrinsic.Formation
