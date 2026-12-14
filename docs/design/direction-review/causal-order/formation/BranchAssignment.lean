import Network

/-!
# BranchAssignment: Unfolding Equivalence under No-Sharing and Determinacy

This module establishes when realizing a formation diagram `D` with one value
per node (`D.Runs R v`, `D.Feasible R`) is equivalent to independently building
its unfolded formation tree at the root (`Builds R (t D.root) v₀`,
`Possible R (t D.root)`):

- **No sharing (`D.NoSharing`)**: on a rooted diagram where each node has a
  unique backward address from `D.root`, addresses uniquely determine nodes
  (`at_unique_node`), the prerequisite map `⟨n, i⟩ ↦ D.src n i` is injective
  (`src_inj`), and any local top-down rule extends from `D.root` by depth
  recursion (`exists_assignment_of_noSharing`). Consequently, every root value
  built by `R` for `t D.root` is realized by a run of `D`
  (`exists_run_root_iff_of_noSharing`, `feasible_iff_of_noSharing`).
- **Determinacy (`Determinate R`)**: when `R` builds at most one value per
  formation tree, shared nodes cannot conflict, so the same root-value and
  feasibility equivalences hold on any rooted unfolding diagram even with
  sharing (`exists_run_root_iff_of_determinate`, `feasible_iff_of_determinate`).

No finiteness, decidability, finite branching, or preset readout is assumed.
-/

set_option autoImplicit false

namespace Intrinsic.Formation.Diagram

universe u

private theorem sigma_snd_eq {α : Type u} {β : α → Type u} {a : α} {x y : β a}
    (h : (⟨a, x⟩ : Sigma β) = ⟨a, y⟩) : x = y :=
  eq_of_heq (Eq.subst (motive := fun p : Sigma β => HEq x p.snd) h HEq.rfl)

variable {S : Type u} {P : S → Type u} {N V : Type u}
variable (D : Diagram P N)

/-- An address from `D.root` reaches at most one node. -/
theorem at_unique_node {m n : N} {p : Addr P} (hm : D.At m p) (hn : D.At n p) : m = n := by
  induction hm generalizing n with
  | root =>
    generalize hq : ([] : Addr P) = q at hn
    cases hn with
    | root => rfl
    | down _ _ => cases hq
  | @down m' p' hm' i ih =>
    generalize hq : (⟨D.op m', i⟩ :: p' : Addr P) = q at hn
    cases hn with
    | root => cases hq
    | @down n' p'' hn' j =>
      injection hq with hhead htail
      cases htail
      have hmn : m' = n' := ih hn'
      cases hmn
      rw [sigma_snd_eq hhead]

/-- Under `NoSharing`, two reachable prerequisite edges targeting the same node
must originate from the same parent node and the same input port. -/
theorem src_inj_of_at (hns : D.NoSharing) {m n : N} {p q : Addr P}
    (hm : D.At m p) (hn : D.At n q) {i : P (D.op m)} {j : P (D.op n)}
    (h : D.src m i = D.src n j) :
    (⟨m, i⟩ : Sigma fun k => P (D.op k)) = ⟨n, j⟩ := by
  have h1 : D.At (D.src m i) (⟨D.op m, i⟩ :: p) := hm.down i
  have h2 : D.At (D.src m i) (⟨D.op n, j⟩ :: q) := by
    rw [h]
    exact hn.down j
  have hpq : (⟨D.op m, i⟩ :: p : Addr P) = ⟨D.op n, j⟩ :: q := hns h1 h2
  injection hpq with hhead htail
  cases htail
  have hmn : m = n := D.at_unique_node hm hn
  cases hmn
  rw [sigma_snd_eq hhead]

/-- On a rooted diagram without sharing, the prerequisite map
`⟨n, i⟩ ↦ D.src n i` is injective. -/
theorem src_inj (hroot : D.Rooted) (hns : D.NoSharing)
    {e₁ e₂ : Sigma fun n => P (D.op n)}
    (h : D.src e₁.1 e₁.2 = D.src e₂.1 e₂.2) : e₁ = e₂ := by
  cases e₁ with
  | mk m i =>
    cases e₂ with
    | mk n j =>
      have ⟨p, hm⟩ := hroot m
      have ⟨q, hn⟩ := hroot n
      exact D.src_inj_of_at hns hm hn h

/-- On a rooted diagram without sharing, any root value `v₀` and local top-down
rule `w` extend to a node assignment `v : N → V` satisfying `v D.root = v₀` and
`v (D.src n i) = w n (v n) i` along every prerequisite port. -/
theorem exists_assignment_of_noSharing (hroot : D.Rooted) (hns : D.NoSharing)
    (v₀ : V) (w : ∀ n, V → P (D.op n) → V) :
    ∃ v : N → V, v D.root = v₀ ∧ ∀ n (i : P (D.op n)), v (D.src n i) = w n (v n) i := by
  let addr : N → Addr P := fun n => Classical.choose (hroot n)
  have haddr : ∀ n, D.At n (addr n) := fun n => Classical.choose_spec (hroot n)
  have haddr_root : addr D.root = [] := hns (haddr D.root) At.root
  have haddr_src : ∀ n (i : P (D.op n)), addr (D.src n i) = ⟨D.op n, i⟩ :: addr n :=
    fun n i => hns (haddr (D.src n i)) ((haddr n).down i)
  let depth : N → Nat := fun n => (addr n).length
  have hdepth_root : depth D.root = 0 := by
    dsimp only [depth]
    rw [haddr_root]
    rfl
  have hdepth_src : ∀ n (i : P (D.op n)), depth (D.src n i) = depth n + 1 := by
    intro n i
    dsimp only [depth]
    rw [haddr_src n i]
    rfl
  let step (f : N → V) (m : N) : V :=
    match Classical.propDecidable (∃ e : Sigma fun k => P (D.op k), D.src e.1 e.2 = m) with
    | .isTrue h => w (Classical.choose h).1 (f (Classical.choose h).1) (Classical.choose h).2
    | .isFalse _ => v₀
  have hstep : ∀ (f : N → V) (n : N) (i : P (D.op n)),
      step f (D.src n i) = w n (f n) i := by
    intro f n i
    have hex : ∃ e : Sigma fun k => P (D.op k), D.src e.1 e.2 = D.src n i := ⟨⟨n, i⟩, rfl⟩
    dsimp only [step]
    cases Classical.propDecidable (∃ e : Sigma fun k => P (D.op k), D.src e.1 e.2 = D.src n i) with
    | isFalse h => exact absurd hex h
    | isTrue h =>
      have heq : Classical.choose h = (⟨n, i⟩ : Sigma fun k => P (D.op k)) :=
        D.src_inj hroot hns (Classical.choose_spec h)
      exact congrArg (fun e : Sigma fun k => P (D.op k) => w e.1 (f e.1) e.2) heq
  let F : Nat → N → V :=
    Nat.rec (motive := fun _ => N → V) (fun _ => v₀) (fun _ prev => step prev)
  let v : N → V := fun n => F (depth n) n
  have hv_root : v D.root = v₀ := by
    dsimp only [v]
    rw [hdepth_root]
    rfl
  have hv_src : ∀ n (i : P (D.op n)), v (D.src n i) = w n (v n) i := by
    intro n i
    dsimp only [v]
    rw [hdepth_src n i]
    exact hstep (F (depth n)) n i
  exact ⟨v, hv_root, hv_src⟩

/-- Unfold `Builds R (t n) v` one step along `ht : D.Unfolds t`. -/
theorem builds_at_node {t : N → Tree P} (ht : D.Unfolds t) {R : Law P V}
    {n : N} {v : V} (h : Builds R (t n) v) :
    ∃ g : P (D.op n) → V, R (D.op n) g v ∧ ∀ i, Builds R (t (D.src n i)) (g i) := by
  rw [ht n] at h
  exact h

/-- On a rooted unfolding diagram without sharing, a value `v₀` is realized at
`D.root` by some run of `R` if and only if `R` builds `v₀` for `t D.root`. -/
theorem exists_run_root_iff_of_noSharing {R : Law P V} (hroot : D.Rooted) (hns : D.NoSharing)
    {t : N → Tree P} (ht : D.Unfolds t) (v₀ : V) :
    (∃ v, D.Runs R v ∧ v D.root = v₀) ↔ Builds R (t D.root) v₀ := by
  constructor
  · intro ⟨v, hv, hrv⟩
    rw [← hrv]
    exact D.runs_builds ht hv D.root
  · intro h₀
    let w (n : N) (v : V) : P (D.op n) → V :=
      match Classical.propDecidable (Builds R (t n) v) with
      | .isTrue h => Classical.choose (D.builds_at_node ht h)
      | .isFalse _ => fun _ => v
    have hw : ∀ n v, Builds R (t n) v →
        R (D.op n) (w n v) v ∧ ∀ i, Builds R (t (D.src n i)) (w n v i) := by
      intro n v hv
      have heq : w n v = Classical.choose (D.builds_at_node ht hv) := by
        dsimp only [w]
        cases Classical.propDecidable (Builds R (t n) v) with
        | isTrue h => rfl
        | isFalse h => exact absurd hv h
      rw [heq]
      exact Classical.choose_spec (D.builds_at_node ht hv)
    have ⟨v, hv_root, hv_src⟩ := D.exists_assignment_of_noSharing hroot hns v₀ w
    have hv_builds_at : ∀ (n : N) (p : Addr P), D.At n p → Builds R (t n) (v n) := by
      intro n p hat
      induction hat with
      | root =>
        rw [hv_root]
        exact h₀
      | @down m _ _ i ih =>
        rw [hv_src m i]
        exact (hw m (v m) ih).2 i
    refine ⟨v, fun n => ?_, hv_root⟩
    have ⟨p, hp⟩ := hroot n
    have hbn : Builds R (t n) (v n) := hv_builds_at n p hp
    have hfun : (fun i => v (D.src n i)) = w n (v n) := funext fun i => hv_src n i
    rw [hfun]
    exact (hw n (v n) hbn).1

/-- On a rooted unfolding diagram without sharing, feasibility under `R` is
equivalent to possibility of the root unfolding `t D.root`. -/
theorem feasible_iff_of_noSharing {R : Law P V} (hroot : D.Rooted) (hns : D.NoSharing)
    {t : N → Tree P} (ht : D.Unfolds t) :
    D.Feasible R ↔ Possible R (t D.root) := by
  constructor
  · exact D.possible_of_feasible ht
  · intro ⟨v₀, h₀⟩
    have ⟨v, hv, _⟩ := (D.exists_run_root_iff_of_noSharing hroot hns ht v₀).mpr h₀
    exact ⟨v, hv⟩

/-- Under a determinate law `R` on a rooted unfolding diagram (even with
sharing), a value `v₀` is realized at `D.root` by some run if and only if `R`
builds `v₀` for `t D.root`. -/
theorem exists_run_root_iff_of_determinate {R : Law P V} (hroot : D.Rooted)
    (hr : Determinate R) {t : N → Tree P} (ht : D.Unfolds t) (v₀ : V) :
    (∃ v, D.Runs R v ∧ v D.root = v₀) ↔ Builds R (t D.root) v₀ := by
  constructor
  · intro ⟨v, hv, hrv⟩
    rw [← hrv]
    exact D.runs_builds ht hv D.root
  · intro h₀
    have hpos : ∀ n, Possible R (t n) := by
      intro n
      have ⟨p, hp⟩ := hroot n
      exact D.live_of_at (hereditary_possible R) ht ⟨v₀, h₀⟩ hp
    let v : N → V := fun n => Classical.choose (hpos n)
    have hv_builds : ∀ n, Builds R (t n) (v n) := fun n => Classical.choose_spec (hpos n)
    have hv_runs : D.Runs R v := by
      intro n
      have ⟨g, hRg, hgkids⟩ := D.builds_at_node ht (hv_builds n)
      have hg : g = fun i => v (D.src n i) :=
        funext fun i => builds_unique hr (hgkids i) (hv_builds (D.src n i))
      rw [hg] at hRg
      exact hRg
    exact ⟨v, hv_runs, builds_unique hr (hv_builds D.root) h₀⟩

/-- Under a determinate law `R` on a rooted unfolding diagram (even with
sharing), feasibility under `R` is equivalent to possibility of the root
unfolding `t D.root`. -/
theorem feasible_iff_of_determinate {R : Law P V} (hroot : D.Rooted) (hr : Determinate R)
    {t : N → Tree P} (ht : D.Unfolds t) :
    D.Feasible R ↔ Possible R (t D.root) := by
  constructor
  · exact D.possible_of_feasible ht
  · intro ⟨v₀, h₀⟩
    have ⟨v, hv, _⟩ := (D.exists_run_root_iff_of_determinate hroot hr ht v₀).mpr h₀
    exact ⟨v, hv⟩

end Intrinsic.Formation.Diagram
