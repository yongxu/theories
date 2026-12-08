import Becoming.Kernel.Modal
import Becoming.CausalAbstraction
import ObservationalChannels.ObservationalFidelity
import ProbabilityClosure.CausalCore
import ProbabilityClosure.CausalSCM
import Mathlib.Tactic

/-!
# Finite Causal DAGs, Pearl Do-Calculus Rules 1–3 & Frontdoor Identifiability (`ProbabilityClosure.CausalDoCalculus`, L2)

Formalizes finite topological structural causal models (`TopoDAG`, `FinDAGSCM`) over `Fin n`
with observational distribution `dagObsDist` and mutilated interventional distributions
`dagDoDist`, establishing:

1. **Ancestral Marginalization & Global Markov Factorization (`dag_anc_marginal_eq`,
   `dag_moralSep_factor`, `dag_dSep_factor`):**
   Every d-separation (`dagDSep`) implies moral-graph separation in the ancestral subgraph
   (`dag_dSep_implies_moralSep`), which factors the joint law across the separated components
   and yields conditional independence `P(A, B, C) * P(C) = P(A, C) * P(B, C)`.
2. **Pearl's Do-Calculus Rules 1–3 (`doCalc_rule1_sound`, `doCalc_rule2_sound`,
   `doCalc_rule3_sound`):**
   Proves soundness of all three mutilated-DAG interventional calculus rules in full generality
   over arbitrary finite topological DAGs on `Fin n`.
3. **4-Variable Frontdoor Identification (`frontdoor_identifies_doDist`):**
   On the `(U, X, M, Y)` frontdoor DAG (`U → X`, `U → Y`, `X → M`, `M → Y`, unobserved `U`),
   applying `doCalc_rule2_sound` and `doCalc_rule3_sound` identifies `P(Y = y | do(X := x₀))`
   uniquely via Pearl's frontdoor adjustment formula.
4. **Direct-Effect Failure Wall (`frontdoor_direct_effect_breaks_formula_wall`):**
   Exhibits an explicit 4-variable model with a direct `X → Y` edge satisfying full `(X, M)`
   overlap where `P(Y = true | do(X := true)) = 3/4` strictly separates from the frontdoor
   formula value `1/2`.

What is not proved (`Rule 2`): continuous/infinite-state SCMs, completeness of do-calculus
over arbitrary semi-Markovian graphs, or empirical verification of DAG structure from finite data.
-/

namespace ProbabilityClosure.CausalDoCalculus

open scoped BigOperators
open Classical
open ObservationalFidelity

/-! ## Part 1: Finite Topological DAGs & Structural Markov Kernels -/

/-- A finite topological DAG on `n` nodes indexed by `Fin n`: every parent `j ∈ pa i` strictly
precedes `i` in the `Fin n` ordering. -/
structure TopoDAG (n : ℕ) where
  pa : Fin n → Finset (Fin n)
  topo : ∀ i j : Fin n, j ∈ pa i → j < i

/-- A finite structural causal model over a topological DAG `dag` with finite node carrier `V`:
each node `i` has a structural Markov kernel `ker i` depending only on its parents `dag.pa i`. -/
structure FinDAGSCM (n : ℕ) (V : Type) [Fintype V] where
  dag : TopoDAG n
  ker : (i : Fin n) → (Fin n → V) → FinDist V
  local_pa : ∀ i (a b : Fin n → V), (∀ j ∈ dag.pa i, a j = b j) → ker i a = ker i b

/-- Incoming-mutilated DAG `G_{\overline{X}}`: removes all incoming edges to nodes in `X`. -/
def dagMutilateIn {n : ℕ} (G : TopoDAG n) (X : Finset (Fin n)) : TopoDAG n where
  pa i := if i ∈ X then ∅ else G.pa i
  topo i j hj := by
    split_ifs at hj
    · exact absurd hj (Finset.notMem_empty j)
    · exact G.topo i j hj

/-- Outgoing-mutilated DAG `G_{\underline{Z}}`: removes all outgoing edges from nodes in `Z`. -/
def dagMutilateOut {n : ℕ} (G : TopoDAG n) (Z : Finset (Fin n)) : TopoDAG n where
  pa i := G.pa i \ Z
  topo i j hj := G.topo i j (Finset.mem_sdiff.mp hj).1

/-- Partial assignment map `do(X := val)` for nodes in `X`. -/
def dagDoAssign {n : ℕ} {V : Type} (X : Finset (Fin n)) (val : Fin n → V) :
    Fin n → Option V :=
  fun i => if i ∈ X then some (val i) else none

/-- Mutilated structural kernels replacing `ker i` by `diracDist v` wherever `doVal i = some v`. -/
noncomputable def dagDoKernel {n : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (ker : (i : Fin n) → (Fin n → V) → FinDist V) (doVal : Fin n → Option V) :
    (i : Fin n) → (Fin n → V) → FinDist V :=
  fun i a =>
    match doVal i with
    | some v => diracDist v
    | none => ker i a

/-- Ancestral closure operator iterated once: adds all parents of nodes currently in `T`. -/
def dagAncStep {n : ℕ} (G : TopoDAG n) (T : Finset (Fin n)) : Finset (Fin n) :=
  T ∪ T.biUnion G.pa

/-- Ancestral closure `Anc_G(S)` of a node subset `S` in `G`. -/
def dagAnc {n : ℕ} (G : TopoDAG n) (S : Finset (Fin n)) : Finset (Fin n) :=
  (dagAncStep G)^[n] S

theorem dag_ancStep_subset {n : ℕ} (G : TopoDAG n) (T : Finset (Fin n)) :
    T ⊆ dagAncStep G T :=
  Finset.subset_union_left

theorem dag_ancStep_mono {n : ℕ} (G : TopoDAG n) {T₁ T₂ : Finset (Fin n)} (h : T₁ ⊆ T₂) :
    dagAncStep G T₁ ⊆ dagAncStep G T₂ :=
  Finset.union_subset_union h (Finset.biUnion_subset_biUnion_of_subset_left G.pa h)

theorem dag_anc_iter_mono {n : ℕ} (G : TopoDAG n) (k : ℕ) {S₁ S₂ : Finset (Fin n)}
    (h : S₁ ⊆ S₂) : (dagAncStep G)^[k] S₁ ⊆ (dagAncStep G)^[k] S₂ := by
  induction k generalizing S₁ S₂ with
  | zero => exact h
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact dag_ancStep_mono G (ih h)

theorem dag_subset_anc_iter {n : ℕ} (G : TopoDAG n) (k : ℕ) (S : Finset (Fin n)) :
    S ⊆ (dagAncStep G)^[k] S := by
  induction k with
  | zero => exact Finset.Subset.rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact ih.trans (dag_ancStep_subset G _)

theorem dag_ancStep_fixpoint {n : ℕ} (G : TopoDAG n) (S : Finset (Fin n)) :
    dagAncStep G (dagAnc G S) = dagAnc G S := by
  by_contra hne
  have hstrict : ∀ j ≤ n, (dagAncStep G)^[j] S ⊂ (dagAncStep G)^[j + 1] S := by
    intro j hj
    refine Finset.ssubset_iff_subset_ne.mpr ⟨dag_ancStep_subset G _, ?_⟩
    intro heq
    have hconst : ∀ m, (dagAncStep G)^[j + m] S = (dagAncStep G)^[j] S := by
      intro m
      induction m with
      | zero => rfl
      | succ m ihm =>
        rw [Nat.add_succ, Function.iterate_succ_apply', ihm, ← Function.iterate_succ_apply', ← heq]
    have h1 := hconst (n - j)
    have h2 := hconst (n + 1 - j)
    rw [show j + (n - j) = n by omega] at h1
    rw [show j + (n + 1 - j) = n + 1 by omega] at h2
    apply hne
    rw [dagAnc, ← Function.iterate_succ_apply', h2, h1]
  have hcard : ∀ j ≤ n + 1, j ≤ ((dagAncStep G)^[j] S).card := by
    intro j hj
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have hlt := Finset.card_lt_card (hstrict j (by omega))
      have ihj := ih (by omega)
      omega
  have hbig := hcard (n + 1) (le_refl _)
  have hle : ((dagAncStep G)^[n + 1] S).card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ ((dagAncStep G)^[n + 1] S)
  omega

theorem dag_subset_anc {n : ℕ} (G : TopoDAG n) (S : Finset (Fin n)) : S ⊆ dagAnc G S :=
  dag_subset_anc_iter G n S

theorem dag_pa_mem_anc {n : ℕ} (G : TopoDAG n) (S : Finset (Fin n))
    {i j : Fin n} (hi : i ∈ dagAnc G S) (hj : j ∈ G.pa i) : j ∈ dagAnc G S := by
  rw [← dag_ancStep_fixpoint G S]
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, hj⟩)

theorem dag_anc_mono {n : ℕ} (G : TopoDAG n) {S₁ S₂ : Finset (Fin n)} (h : S₁ ⊆ S₂) :
    dagAnc G S₁ ⊆ dagAnc G S₂ :=
  dag_anc_iter_mono G n h

theorem dag_anc_min {n : ℕ} (G : TopoDAG n) {S T : Finset (Fin n)}
    (hST : S ⊆ T) (hclosed : ∀ i ∈ T, ∀ j ∈ G.pa i, j ∈ T) :
    dagAnc G S ⊆ T := by
  have hfix : dagAncStep G T = T := by
    refine Finset.Subset.antisymm ?_ (dag_ancStep_subset G T)
    refine Finset.union_subset Finset.Subset.rfl ?_
    intro j hj
    obtain ⟨i, hi, hji⟩ := Finset.mem_biUnion.mp hj
    exact hclosed i hi j hji
  have hiter : ∀ k, (dagAncStep G)^[k] T = T := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hfix]
  calc dagAnc G S
      ⊆ dagAnc G T := dag_anc_mono G hST
    _ = T := hiter n

theorem dag_anc_graph_mono {n : ℕ} {G₁ G₂ : TopoDAG n}
    (hpa : ∀ i, G₁.pa i ⊆ G₂.pa i) (S : Finset (Fin n)) :
    dagAnc G₁ S ⊆ dagAnc G₂ S :=
  dag_anc_min G₁ (dag_subset_anc G₂ S) fun i hi j hj =>
    dag_pa_mem_anc G₂ S hi (hpa i hj)

theorem dag_anc_union {n : ℕ} (G : TopoDAG n) (S₁ S₂ : Finset (Fin n)) :
    dagAnc G (S₁ ∪ S₂) = dagAnc G S₁ ∪ dagAnc G S₂ := by
  refine Finset.Subset.antisymm ?_ ?_
  · refine dag_anc_min G (Finset.union_subset_union (dag_subset_anc G S₁) (dag_subset_anc G S₂)) ?_
    intro i hi j hj
    rcases Finset.mem_union.mp hi with hi₁ | hi₂
    · exact Finset.mem_union_left _ (dag_pa_mem_anc G S₁ hi₁ hj)
    · exact Finset.mem_union_right _ (dag_pa_mem_anc G S₂ hi₂ hj)
  · exact Finset.union_subset (dag_anc_mono G Finset.subset_union_left)
      (dag_anc_mono G Finset.subset_union_right)

/-- Reverse topological marginalization identity: for any parent-closed subset `U` of `Fin n` and
any family of topological kernels `ker`, summing `∏ i, (ker i a).w (a i)` over all assignments
`a` agreeing with `a₀` on `U` yields `∏ i ∈ U, (ker i a₀).w (a₀ i)`. -/
theorem dag_anc_marginal_prod_eq {n : ℕ} {V : Type} [Fintype V]
    (G : TopoDAG n) (ker : (i : Fin n) → (Fin n → V) → FinDist V)
    (hloc : ∀ i (a b : Fin n → V), (∀ j ∈ G.pa i, a j = b j) → ker i a = ker i b)
    (U : Finset (Fin n)) (hclosed : ∀ i ∈ U, ∀ j ∈ G.pa i, j ∈ U) :
    ∀ k ≤ n, ∀ a₀ : Fin n → V,
      ∑ a ∈ Finset.univ.filter (fun a : Fin n → V =>
          ∀ i ∈ U ∪ Finset.univ.filter (fun i : Fin n => i.1 < n - k), a i = a₀ i),
        (∏ i : Fin n, (ker i a).w (a i)) =
      ∏ i ∈ U ∪ Finset.univ.filter (fun i : Fin n => i.1 < n - k), (ker i a₀).w (a₀ i)
  | 0, _, a₀ => by
    have hW0 : U ∪ Finset.univ.filter (fun i : Fin n => i.1 < n - 0) = Finset.univ := by
      ext i
      simp [i.isLt]
    rw [hW0]
    have hfilt : Finset.univ.filter (fun a : Fin n → V => ∀ i ∈ Finset.univ, a i = a₀ i) = {a₀} := by
      ext a
      simp [funext_iff]
    rw [hfilt, Finset.sum_singleton]
  | k + 1, hk, a₀ => by
    let Wk : Finset (Fin n) := U ∪ Finset.univ.filter (fun i : Fin n => i.1 < n - k)
    let Wk1 : Finset (Fin n) := U ∪ Finset.univ.filter (fun i : Fin n => i.1 < n - (k + 1))
    let idx : Fin n := ⟨n - (k + 1), by omega⟩
    by_cases hidx : idx ∈ U
    · have heq : Wk = Wk1 := by
        ext i
        simp only [Wk, Wk1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (hi | hlt)
          · exact Or.inl hi
          · by_cases hi_idx : i = idx
            · subst hi_idx; exact Or.inl hidx
            · have : i.1 ≠ n - (k + 1) := fun he => hi_idx (Fin.ext he)
              exact Or.inr (by omega)
        · rintro (hi | hlt)
          · exact Or.inl hi
          · exact Or.inr (by omega)
      have ih := dag_anc_marginal_prod_eq G ker hloc U hclosed k (by omega) a₀
      change ∑ a ∈ Finset.univ.filter (fun a => ∀ i ∈ Wk, a i = a₀ i),
          (∏ i : Fin n, (ker i a).w (a i)) = ∏ i ∈ Wk, (ker i a₀).w (a₀ i) at ih
      change ∑ a ∈ Finset.univ.filter (fun a => ∀ i ∈ Wk1, a i = a₀ i),
          (∏ i : Fin n, (ker i a).w (a i)) = ∏ i ∈ Wk1, (ker i a₀).w (a₀ i)
      rwa [← heq]
    · have hnotin : idx ∉ Wk1 := by
        simp [Wk1, hidx, idx]
      have hW_ins : Wk = insert idx Wk1 := by
        ext i
        simp only [Wk, Wk1, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro (hi | hlt)
          · exact Or.inr (Or.inl hi)
          · by_cases hi_idx : i = idx
            · exact Or.inl hi_idx
            · have : i.1 ≠ n - (k + 1) := fun he => hi_idx (Fin.ext he)
              exact Or.inr (Or.inr (by omega))
        · rintro (rfl | hi | hlt)
          · exact Or.inr (by simp [idx]; omega)
          · exact Or.inl hi
          · exact Or.inr (by omega)
      let Sk1 := Finset.univ.filter (fun a : Fin n → V => ∀ i ∈ Wk1, a i = a₀ i)
      have hpart :
          ∑ a ∈ Sk1, (∏ i : Fin n, (ker i a).w (a i)) =
            ∑ v : V, ∑ a ∈ Sk1.filter (fun a => a idx = v),
              (∏ i : Fin n, (ker i a).w (a i)) :=
        (Finset.sum_fiberwise Sk1 (fun a => a idx) (fun a => ∏ i : Fin n, (ker i a).w (a i))).symm
      rw [show Finset.univ.filter (fun a : Fin n → V => ∀ i ∈ Wk1, a i = a₀ i) = Sk1 from rfl, hpart]
      have hfib : ∀ v : V,
          ∑ a ∈ Sk1.filter (fun a => a idx = v), (∏ i : Fin n, (ker i a).w (a i)) =
            ∏ i ∈ Wk, (ker i (Function.update a₀ idx v)).w ((Function.update a₀ idx v) i) := by
        intro v
        have hfilt_eq : Sk1.filter (fun a => a idx = v) =
            Finset.univ.filter (fun a : Fin n → V => ∀ i ∈ Wk, a i = Function.update a₀ idx v i) := by
          ext a
          simp only [Sk1, Finset.mem_filter, Finset.mem_univ, true_and, hW_ins,
            Finset.mem_insert, forall_eq_or_imp, Function.update_self]
          constructor
          · rintro ⟨ha, hidxv⟩
            refine ⟨hidxv, fun i hi => ?_⟩
            have hne : i ≠ idx := fun he => hnotin (he ▸ hi)
            rw [Function.update_of_ne hne]
            exact ha i hi
          · rintro ⟨hidxv, ha⟩
            refine ⟨fun i hi => ?_, hidxv⟩
            have hne : i ≠ idx := fun he => hnotin (he ▸ hi)
            rw [← Function.update_of_ne hne v a₀]
            exact ha i hi
        rw [hfilt_eq]
        exact dag_anc_marginal_prod_eq G ker hloc U hclosed k (by omega) (Function.update a₀ idx v)
      calc ∑ v : V, ∑ a ∈ Sk1.filter (fun a => a idx = v), (∏ i : Fin n, (ker i a).w (a i))
          = ∑ v : V, ∏ i ∈ Wk, (ker i (Function.update a₀ idx v)).w
              ((Function.update a₀ idx v) i) := Finset.sum_congr rfl fun v _ => hfib v
        _ = ∑ v : V, (ker idx a₀).w v * ∏ i ∈ Wk1, (ker i a₀).w (a₀ i) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [hW_ins, Finset.prod_insert hnotin, Function.update_self]
            have hker_idx : ker idx (Function.update a₀ idx v) = ker idx a₀ := by
              refine hloc idx _ _ fun j hj => ?_
              have hlt := G.topo idx j hj
              have hne : j ≠ idx := Fin.ne_of_lt hlt
              exact Function.update_of_ne hne v a₀
            rw [hker_idx]
            congr 1
            refine Finset.prod_congr rfl fun i hi => ?_
            have hine : i ≠ idx := fun he => hnotin (he ▸ hi)
            have hker_i : ker i (Function.update a₀ idx v) = ker i a₀ := by
              refine hloc i _ _ fun j hj => ?_
              have hj_ne : j ≠ idx := by
                intro he
                subst he
                rcases Finset.mem_union.mp hi with hiU | hi_lt
                · exact hidx (hclosed i hiU idx hj)
                · have hji := G.topo i idx hj
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, idx] at hi_lt hji
                  have : idx.1 < i.1 := hji
                  simp [idx] at this
                  omega
              exact Function.update_of_ne hj_ne v a₀
            rw [hker_i, Function.update_of_ne hine]
        _ = (∑ v : V, (ker idx a₀).w v) * ∏ i ∈ Wk1, (ker i a₀).w (a₀ i) :=
            (Finset.sum_mul _ _ _).symm
        _ = ∏ i ∈ Wk1, (ker i a₀).w (a₀ i) := by
            rw [(ker idx a₀).sum_eq_one, one_mul]

/-- Joint distribution over `Fin n → V` induced by topological kernels `ker`. -/
noncomputable def dagJointOfKer {n : ℕ} {V : Type} [Fintype V] [Nonempty V]
    (G : TopoDAG n) (ker : (i : Fin n) → (Fin n → V) → FinDist V)
    (hloc : ∀ i (a b : Fin n → V), (∀ j ∈ G.pa i, a j = b j) → ker i a = ker i b) :
    FinDist (Fin n → V) where
  w a := ∏ i : Fin n, (ker i a).w (a i)
  nonneg a := Finset.prod_nonneg fun i _ => (ker i a).nonneg (a i)
  sum_eq_one := by
    let a₀ : Fin n → V := fun _ => Classical.arbitrary V
    have h := dag_anc_marginal_prod_eq G ker hloc ∅ (fun i hi => absurd hi (Finset.notMem_empty i))
      n (le_refl n) a₀
    simp only [Finset.empty_union, Nat.sub_self, Nat.not_lt_zero, Finset.filter_False] at h
    simpa using h

/-- Exact ancestral marginalization formula for `dagJointOfKer`: summing over assignments outside
a parent-closed set `U` yields the product over `U`. -/
theorem dag_jointOfKer_anc_marginal {n : ℕ} {V : Type} [Fintype V] [Nonempty V]
    (G : TopoDAG n) (ker : (i : Fin n) → (Fin n → V) → FinDist V)
    (hloc : ∀ i (a b : Fin n → V), (∀ j ∈ G.pa i, a j = b j) → ker i a = ker i b)
    (U : Finset (Fin n)) (hclosed : ∀ i ∈ U, ∀ j ∈ G.pa i, j ∈ U) (a₀ : Fin n → V) :
    ∑ a ∈ Finset.univ.filter (fun a : Fin n → V => ∀ i ∈ U, a i = a₀ i),
      (dagJointOfKer G ker hloc).w a =
    ∏ i ∈ U, (ker i a₀).w (a₀ i) := by
  have h := dag_anc_marginal_prod_eq G ker hloc U hclosed n (le_refl n) a₀
  simpa [dagJointOfKer] using h

/-- Observational joint distribution `obsDist` of a `FinDAGSCM`. -/
noncomputable def dagObsDist {n : ℕ} {V : Type} [Fintype V] [Nonempty V]
    (M : FinDAGSCM n V) : FinDist (Fin n → V) :=
  dagJointOfKer M.dag M.ker M.local_pa

/-- Locality of mutilated kernels `dagDoKernel M.ker (dagDoAssign X x)` with respect to the
incoming-mutilated DAG `dagMutilateIn M.dag X`. -/
theorem dag_doKernel_local {n : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (M : FinDAGSCM n V) (X : Finset (Fin n)) (x : Fin n → V) :
    ∀ i (a b : Fin n → V), (∀ j ∈ (dagMutilateIn M.dag X).pa i, a j = b j) →
      dagDoKernel M.ker (dagDoAssign X x) i a = dagDoKernel M.ker (dagDoAssign X x) i b := by
  intro i a b hpa
  dsimp only [dagDoKernel, dagDoAssign, dagMutilateIn] at *
  by_cases hi : i ∈ X
  · simp [hi]
  · simp only [hi, ↓reduceIte] at hpa ⊢
    exact M.local_pa i a b hpa

/-- Mutilated interventional distribution `doDist` of `M` under `do(X := x)`. -/
noncomputable def dagDoDist {n : ℕ} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (M : FinDAGSCM n V) (X : Finset (Fin n)) (x : Fin n → V) : FinDist (Fin n → V) :=
  dagJointOfKer (dagMutilateIn M.dag X) (dagDoKernel M.ker (dagDoAssign X x))
    (dag_doKernel_local M X x)

/-- Event probability `P(∀ i ∈ S, A_i = val_i)` under a finite joint distribution `P`. -/
noncomputable def dagEventProb {n : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (P : FinDist (Fin n → V)) (S : Finset (Fin n)) (val : Fin n → V) : ℝ :=
  ∑ a : Fin n → V, if (∀ i ∈ S, a i = val i) then P.w a else 0

/-- Conditional probability `P(Y = val|_Y | C = val|_C)` defined as `P(Y ∪ C) / P(C)`. -/
noncomputable def dagCondProb {n : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (P : FinDist (Fin n → V)) (Y C : Finset (Fin n)) (val : Fin n → V) : ℝ :=
  dagEventProb P (Y ∪ C) val / dagEventProb P C val

theorem dag_eventProb_nonneg {n : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (P : FinDist (Fin n → V)) (S : Finset (Fin n)) (val : Fin n → V) :
    0 ≤ dagEventProb P S val :=
  Finset.sum_nonneg fun a _ => by split_ifs <;> [exact P.nonneg a; exact le_rfl]

theorem dag_eventProb_mono {n : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (P : FinDist (Fin n → V)) {S₁ S₂ : Finset (Fin n)} (h : S₁ ⊆ S₂) (val : Fin n → V) :
    dagEventProb P S₂ val ≤ dagEventProb P S₁ val := by
  refine Finset.sum_le_sum fun a _ => ?_
  split_ifs with h2 h1 h1
  · exact le_rfl
  · exact absurd (fun i hi => h2 i (h hi)) h1
  · exact P.nonneg a
  · exact le_rfl

theorem dag_doDist_restrict_X {n : ℕ} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (M : FinDAGSCM n V) (X S : Finset (Fin n)) (val : Fin n → V) :
    dagEventProb (dagDoDist M X val) (X ∪ S) val = dagEventProb (dagDoDist M X val) S val := by
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases haX : ∀ i ∈ X, a i = val i
  · have hiff : (∀ i ∈ X ∪ S, a i = val i) ↔ (∀ i ∈ S, a i = val i) := by
      simp [Finset.mem_union, haX]
    simp [hiff]
  · rw [if_neg (fun h => haX fun i hi => h i (Finset.mem_union_left S hi))]
    split_ifs with hS
    · obtain ⟨i₀, hi₀X, hi₀ne⟩ := not_forall.mp haX
      obtain ⟨hi₀m, hne⟩ := not_imp.mp hi₀ne
      have hw0 : (dagDoDist M X val).w a = 0 := by
        dsimp only [dagDoDist, dagJointOfKer]
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        simp [dagDoKernel, dagDoAssign, hi₀m, diracDist, FiniteProb.diracDist, hne]
      exact hw0.symm
    · rfl

/-! ## Part 2: D-Separation, Moral-Graph Separation, & Global Markov Factorization -/

/-- Active-trail reachability from `A` avoiding `C` in `G`:
`d = false` represents a trail ending with an arrow out of `v` (`... ← v`, or `v ∈ A \ C`);
`d = true` represents a trail ending with an arrow into `v` (`... → v`). -/
inductive ActiveState {n : ℕ} (G : TopoDAG n) (A C : Finset (Fin n)) : Bool → Fin n → Prop where
  | base {a : Fin n} : a ∈ A → a ∉ C → ActiveState G A C false a
  | fwd_from_out {v w : Fin n} :
      ActiveState G A C false v → v ∈ G.pa w → w ∉ C → ActiveState G A C true w
  | fwd_from_in {v w : Fin n} :
      ActiveState G A C true v → v ∈ G.pa w → w ∉ C → ActiveState G A C true w
  | bwd_from_out {v w : Fin n} :
      ActiveState G A C false v → w ∈ G.pa v → w ∉ C → ActiveState G A C false w
  | collider_jump {u c w : Fin n} {d : Bool} :
      ActiveState G A C d u → u ∈ G.pa c → w ∈ G.pa c → c ∈ dagAnc G C → w ∉ C →
      ActiveState G A C false w

/-- D-separation `dagDSep G A B C`: no node in `B` is active-trail reachable from `A` given `C`. -/
def dagDSep {n : ℕ} (G : TopoDAG n) (A B C : Finset (Fin n)) : Prop :=
  ∀ b ∈ B, ∀ d : Bool, ¬ ActiveState G A C d b

theorem dag_activeState_not_mem_C {n : ℕ} {G : TopoDAG n} {A C : Finset (Fin n)}
    {d : Bool} {v : Fin n} (h : ActiveState G A C d v) : v ∉ C := by
  cases h <;> assumption

theorem dag_activeState_subgraph {n : ℕ} {G₁ G₂ : TopoDAG n}
    (hpa : ∀ i, G₁.pa i ⊆ G₂.pa i) {A C : Finset (Fin n)} {d : Bool} {v : Fin n}
    (h : ActiveState G₁ A C d v) : ActiveState G₂ A C d v := by
  induction h with
  | base ha hC => exact .base ha hC
  | fwd_from_out _ hvw hwC ih => exact .fwd_from_out ih (hpa _ hvw) hwC
  | fwd_from_in _ hvw hwC ih => exact .fwd_from_in ih (hpa _ hvw) hwC
  | bwd_from_out _ hwv hwC ih => exact .bwd_from_out ih (hpa _ hwv) hwC
  | collider_jump _ huc hwc hc hwC ih =>
    exact .collider_jump ih (hpa _ huc) (hpa _ hwc) (dag_anc_graph_mono hpa C hc) hwC

theorem dag_dSep_subgraph {n : ℕ} {G₁ G₂ : TopoDAG n}
    (hpa : ∀ i, G₁.pa i ⊆ G₂.pa i) {A B C : Finset (Fin n)}
    (h : dagDSep G₂ A B C) : dagDSep G₁ A B C :=
  fun b hb d hact => h b hb d (dag_activeState_subgraph hpa hact)

theorem dag_dSep_mono_right {n : ℕ} (G : TopoDAG n) {A B₁ B₂ C : Finset (Fin n)}
    (hsub : B₁ ⊆ B₂) (h : dagDSep G A B₂ C) : dagDSep G A B₁ C :=
  fun b hb d hact => h b (hsub hb) d hact

/-- Undirected adjacency in the moralized ancestral subgraph `Moral(G|_U)`. -/
def dagMoralAdj {n : ℕ} (G : TopoDAG n) (U : Finset (Fin n)) (u v : Fin n) : Prop :=
  (u ∈ U ∧ v ∈ U) ∧
    (u ∈ G.pa v ∨ v ∈ G.pa u ∨ ∃ w ∈ U, u ∈ G.pa w ∧ v ∈ G.pa w)

/-- One-step moral-graph expansion inside `U \ C`. -/
noncomputable def dagMoralStep {n : ℕ} (G : TopoDAG n) (U C T : Finset (Fin n)) : Finset (Fin n) :=
  T ∪ Finset.univ.filter (fun v : Fin n => v ∈ U ∧ v ∉ C ∧ ∃ u ∈ T, dagMoralAdj G U u v)

/-- Connected component of `A \ C` in `Moral(G|_U) \ C`. -/
noncomputable def dagMoralComp {n : ℕ} (G : TopoDAG n) (U A C : Finset (Fin n)) : Finset (Fin n) :=
  (dagMoralStep G U C)^[n] (A \ C)

/-- Separation in the moralized ancestral graph `Moral(G|_{Anc(A ∪ B ∪ C)})`. -/
def dagMoralSep {n : ℕ} (G : TopoDAG n) (A B C : Finset (Fin n)) : Prop :=
  Disjoint (dagMoralComp G (dagAnc G (A ∪ B ∪ C)) A C) (B \ C)

theorem dag_moralStep_subset {n : ℕ} (G : TopoDAG n) (U C T : Finset (Fin n)) :
    T ⊆ dagMoralStep G U C T :=
  Finset.subset_union_left

theorem dag_subset_moralComp {n : ℕ} (G : TopoDAG n) (U A C : Finset (Fin n)) :
    A \ C ⊆ dagMoralComp G U A C := by
  have h : ∀ k, A \ C ⊆ (dagMoralStep G U C)^[k] (A \ C) := by
    intro k
    induction k with
    | zero => exact Finset.Subset.rfl
    | succ k ih =>
      simp only [Function.iterate_succ_apply']
      exact ih.trans (dag_moralStep_subset G U C _)
  exact h n

theorem dag_moralComp_subset {n : ℕ} (G : TopoDAG n) (U A C : Finset (Fin n))
    (hAU : A \ C ⊆ U \ C) :
    dagMoralComp G U A C ⊆ U \ C := by
  have h : ∀ k, (dagMoralStep G U C)^[k] (A \ C) ⊆ U \ C := by
    intro k
    induction k with
    | zero => exact hAU
    | succ k ih =>
      simp only [Function.iterate_succ_apply']
      refine Finset.union_subset ih ?_
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact Finset.mem_sdiff.mpr ⟨hv.1, hv.2.1⟩
  exact h n

theorem dag_moralComp_fixpoint {n : ℕ} (G : TopoDAG n) (U A C : Finset (Fin n)) :
    dagMoralStep G U C (dagMoralComp G U A C) = dagMoralComp G U A C := by
  by_contra hne
  have hstrict : ∀ j ≤ n, (dagMoralStep G U C)^[j] (A \ C) ⊂ (dagMoralStep G U C)^[j + 1] (A \ C) := by
    intro j hj
    refine Finset.ssubset_iff_subset_ne.mpr ⟨dag_moralStep_subset G U C _, ?_⟩
    intro heq
    have hconst : ∀ m, (dagMoralStep G U C)^[j + m] (A \ C) = (dagMoralStep G U C)^[j] (A \ C) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ihm =>
        rw [Nat.add_succ, Function.iterate_succ_apply', ihm, ← Function.iterate_succ_apply', ← heq]
    have h1 := hconst (n - j)
    have h2 := hconst (n + 1 - j)
    rw [show j + (n - j) = n by omega] at h1
    rw [show j + (n + 1 - j) = n + 1 by omega] at h2
    apply hne
    rw [dagMoralComp, ← Function.iterate_succ_apply', h2, h1]
  have hcard : ∀ j ≤ n + 1, j ≤ ((dagMoralStep G U C)^[j] (A \ C)).card := by
    intro j hj
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have hlt := Finset.card_lt_card (hstrict j (by omega))
      have ihj := ih (by omega)
      omega
  have hbig := hcard (n + 1) (le_refl _)
  have hle : ((dagMoralStep G U C)^[n + 1] (A \ C)).card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ ((dagMoralStep G U C)^[n + 1] (A \ C))
  omega

theorem dag_moralComp_adj_closed {n : ℕ} (G : TopoDAG n) (U A C : Finset (Fin n))
    {u v : Fin n} (hu : u ∈ dagMoralComp G U A C) (hvU : v ∈ U) (hvC : v ∉ C)
    (hadj : dagMoralAdj G U u v) : v ∈ dagMoralComp G U A C := by
  rw [← dag_moralComp_fixpoint G U A C]
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvU, hvC, u, hu, hadj⟩)

theorem dag_activeState_anc_bwd {n : ℕ} (G : TopoDAG n) (A C : Finset (Fin n))
    {u : Fin n} (huC : u ∉ dagAnc G C) (huA : u ∈ dagAnc G A) :
    ActiveState G A C false u := by
  have hk : ∀ k, ∀ v ∈ (dagAncStep G)^[k] A, v ∉ dagAnc G C → ActiveState G A C false v := by
    intro k
    induction k with
    | zero =>
      intro v hv hvC
      exact .base hv (fun hmem => hvC (dag_subset_anc G C hmem))
    | succ k ih =>
      intro v hv hvC
      rw [Function.iterate_succ_apply'] at hv
      rcases Finset.mem_union.mp hv with hv_prev | hv_new
      · exact ih v hv_prev hvC
      · obtain ⟨w, hw, hvw⟩ := Finset.mem_biUnion.mp hv_new
        have hwC : w ∉ dagAnc G C := fun hmem => hvC (dag_pa_mem_anc G C hmem hvw)
        have hvC' : v ∉ C := fun hmem => hvC (dag_subset_anc G C hmem)
        exact .bwd_from_out (ih w hw hwC) hvw hvC'
  exact hk n u huA huC

theorem dag_activeState_anc_fwd {n : ℕ} (G : TopoDAG n) (A B C : Finset (Fin n))
    {u : Fin n} {d : Bool} (hact : ActiveState G A C d u)
    (huC : u ∉ dagAnc G C) (huB : u ∈ dagAnc G B) :
    ∃ b ∈ B, ∃ d' : Bool, ActiveState G A C d' b := by
  have hk : ∀ k, ∀ v ∈ (dagAncStep G)^[k] B, v ∉ dagAnc G C →
      (∀ d0 : Bool, ActiveState G A C d0 v → ∃ b ∈ B, ∃ d' : Bool, ActiveState G A C d' b) := by
    intro k
    induction k with
    | zero =>
      intro v hv _ d0 hact0
      exact ⟨v, hv, d0, hact0⟩
    | succ k ih =>
      intro v hv hvC d0 hact0
      rw [Function.iterate_succ_apply'] at hv
      rcases Finset.mem_union.mp hv with hv_prev | hv_new
      · exact ih v hv_prev hvC d0 hact0
      · obtain ⟨w, hw, hvw⟩ := Finset.mem_biUnion.mp hv_new
        have hwC : w ∉ dagAnc G C := fun hmem => hvC (dag_pa_mem_anc G C hmem hvw)
        have hwC' : w ∉ C := fun hmem => hwC (dag_subset_anc G C hmem)
        have hactw : ActiveState G A C true w := by
          cases d0
          · exact .fwd_from_out hact0 hvw hwC'
          · exact .fwd_from_in hact0 hvw hwC'
        exact ih w hw hwC true hactw
  exact hk n u huB huC d hact

/-- **D-Separation Implies Moral-Graph Separation (`dag_dSep_implies_moralSep`):**
Every active-trail d-separation `dagDSep G A B C` implies separation in the moralized ancestral
subgraph `Moral(G|_{Anc(A ∪ B ∪ C)})`. -/
theorem dag_dSep_implies_moralSep {n : ℕ} (G : TopoDAG n) (A B C : Finset (Fin n))
    (hdsep : dagDSep G A B C) : dagMoralSep G A B C := by
  let U := dagAnc G (A ∪ B ∪ C)
  have hU_split : U = dagAnc G A ∪ dagAnc G B ∪ dagAnc G C := by
    simp only [U, dag_anc_union]
  have hstep : ∀ k, ∀ v ∈ (dagMoralStep G U C)^[k] (A \ C),
      (∃ d, ActiveState G A C d v) ∨ (∃ b ∈ B, ∃ d, ActiveState G A C d b) := by
    intro k
    induction k with
    | zero =>
      intro v hv
      obtain ⟨hvA, hvC⟩ := Finset.mem_sdiff.mp hv
      exact Or.inl ⟨false, .base hvA hvC⟩
    | succ k ih =>
      intro v hv
      rw [Function.iterate_succ_apply'] at hv
      rcases Finset.mem_union.mp hv with hv_prev | hv_new
      · exact ih v hv_prev
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv_new
        obtain ⟨_, hvC, u, hu, hadj⟩ := hv_new
        rcases ih u hu with ⟨d, hact_u⟩ | hwin
        · obtain ⟨⟨huU, _⟩, hadj_disj⟩ := hadj
          rcases hadj_disj with huv | hvu | ⟨w, hwU, huw, hvw⟩
          · cases d
            · exact Or.inl ⟨true, .fwd_from_out hact_u huv hvC⟩
            · exact Or.inl ⟨true, .fwd_from_in hact_u huv hvC⟩
          · cases hact_u with
            | base ha hC => exact Or.inl ⟨false, .bwd_from_out (.base ha hC) hvu hvC⟩
            | bwd_from_out hprev hp hC =>
              exact Or.inl ⟨false, .bwd_from_out (.bwd_from_out hprev hp hC) hvu hvC⟩
            | collider_jump hprev hp1 hp2 hc hC =>
              exact Or.inl ⟨false, .bwd_from_out (.collider_jump hprev hp1 hp2 hc hC) hvu hvC⟩
            | fwd_from_out hprev hp hC =>
              by_cases huC_anc : u ∈ dagAnc G C
              · exact Or.inl ⟨false, .collider_jump hprev hp hvu huC_anc hvC⟩
              · have huAB : u ∈ dagAnc G A ∪ dagAnc G B := by
                  have := hU_split ▸ huU
                  simpa [Finset.mem_union, huC_anc] using this
                rcases Finset.mem_union.mp huAB with huA | huB
                · exact Or.inl ⟨false, .bwd_from_out (dag_activeState_anc_bwd G A C huC_anc huA) hvu hvC⟩
                · exact Or.inr (dag_activeState_anc_fwd G A B C (.fwd_from_out hprev hp hC) huC_anc huB)
            | fwd_from_in hprev hp hC =>
              by_cases huC_anc : u ∈ dagAnc G C
              · exact Or.inl ⟨false, .collider_jump hprev hp hvu huC_anc hvC⟩
              · have huAB : u ∈ dagAnc G A ∪ dagAnc G B := by
                  have := hU_split ▸ huU
                  simpa [Finset.mem_union, huC_anc] using this
                rcases Finset.mem_union.mp huAB with huA | huB
                · exact Or.inl ⟨false, .bwd_from_out (dag_activeState_anc_bwd G A C huC_anc huA) hvu hvC⟩
                · exact Or.inr (dag_activeState_anc_fwd G A B C (.fwd_from_in hprev hp hC) huC_anc huB)
          · by_cases hwC_anc : w ∈ dagAnc G C
            · exact Or.inl ⟨false, .collider_jump hact_u huw hvw hwC_anc hvC⟩
            · have hwAB : w ∈ dagAnc G A ∪ dagAnc G B := by
                have := hU_split ▸ hwU
                simpa [Finset.mem_union, hwC_anc] using this
              rcases Finset.mem_union.mp hwAB with hwA | hwB
              · exact Or.inl ⟨false, .bwd_from_out (dag_activeState_anc_bwd G A C hwC_anc hwA) hvw hvC⟩
              · have hwC : w ∉ C := fun hmem => hwC_anc (dag_subset_anc G C hmem)
                have hact_w : ActiveState G A C true w := by
                  cases d
                  · exact .fwd_from_out hact_u huw hwC
                  · exact .fwd_from_in hact_u huw hwC
                exact Or.inr (dag_activeState_anc_fwd G A B C hact_w hwC_anc hwB)
        · exact Or.inr hwin
  rw [dagMoralSep, Finset.disjoint_left]
  intro b hb_comp hb_BC
  have hbB : b ∈ B := (Finset.mem_sdiff.mp hb_BC).1
  rcases hstep n b hb_comp with ⟨d, hact⟩ | ⟨b', hb', d', hact'⟩
  · exact hdsep b hbB d hact
  · exact hdsep b' hb' d' hact'

/-- Splice two assignments `a₁, a₂ : Fin n → V` across a partition `U₁_base`. -/
def dagSplice {n : ℕ} {V : Type} (U₁_base : Finset (Fin n)) (a₁ a₂ : Fin n → V) :
    Fin n → V :=
  fun i => if i ∈ U₁_base then a₁ i else a₂ i

/-- Moral-graph partition of `U := dagAnc G (A ∪ B ∪ C)` separating `A` from `B` given `C`. -/
structure MoralPartition {n : ℕ} (G : TopoDAG n) (A B C : Finset (Fin n)) where
  U₁ : Finset (Fin n)
  U₂ : Finset (Fin n)
  U₁_base : Finset (Fin n)
  disj : Disjoint U₁ U₂
  union_eq : U₁ ∪ U₂ = dagAnc G (A ∪ B ∪ C)
  base_sub : U₁_base ⊆ dagAnc G (A ∪ B ∪ C) \ C
  U₁_closed : ∀ i ∈ U₁, insert i (G.pa i) ⊆ U₁_base ∪ C
  U₂_closed : ∀ i ∈ U₂, insert i (G.pa i) ⊆ dagAnc G (A ∪ B ∪ C) \ U₁_base
  A_sub : A ⊆ U₁_base ∪ C
  B_sub : B ⊆ dagAnc G (A ∪ B ∪ C) \ U₁_base

/-- Construct a `MoralPartition` from `dagMoralSep G A B C`. -/
noncomputable def dag_moralPartition {n : ℕ} (G : TopoDAG n) (A B C : Finset (Fin n))
    (hsep : dagMoralSep G A B C) : MoralPartition G A B C := by
  let U := dagAnc G (A ∪ B ∪ C)
  let U₁_base := dagMoralComp G U A C
  let U₁ := U.filter (fun i => ∃ u ∈ U₁_base, u ∈ insert i (G.pa i))
  let U₂ := U \ U₁
  have hU_closed : ∀ i ∈ U, ∀ j ∈ G.pa i, j ∈ U := fun i hi j hj => dag_pa_mem_anc G _ hi hj
  have hAU : A \ C ⊆ U \ C := Finset.sdiff_subset_sdiff
    ((Finset.subset_union_left.trans Finset.subset_union_left).trans (dag_subset_anc G _))
    Finset.Subset.rfl
  have hBase_sub : U₁_base ⊆ U \ C := dag_moralComp_subset G U A C hAU
  have hNoCross : ∀ i ∈ U, ∀ u ∈ insert i (G.pa i), ∀ v ∈ insert i (G.pa i),
      u ∈ U₁_base → v ∈ U \ (U₁_base ∪ C) → False := by
    intro i hiU u hu v hv huBase hvOther
    have hvU : v ∈ U := (Finset.mem_sdiff.mp hvOther).1
    have hvNot : v ∉ U₁_base ∪ C := (Finset.mem_sdiff.mp hvOther).2
    have hvNotBase : v ∉ U₁_base := fun h => hvNot (Finset.mem_union_left C h)
    have hvNotC : v ∉ C := fun h => hvNot (Finset.mem_union_right U₁_base h)
    have huU : u ∈ U := (Finset.mem_sdiff.mp (hBase_sub huBase)).1
    have hadj : dagMoralAdj G U u v := by
      refine ⟨⟨huU, hvU⟩, ?_⟩
      rcases Finset.mem_insert.mp hu with rfl | hu_pa
      · rcases Finset.mem_insert.mp hv with rfl | hv_pa
        · exact absurd huBase hvNotBase
        · exact Or.inr (Or.inl hv_pa)
      · rcases Finset.mem_insert.mp hv with rfl | hv_pa
        · exact Or.inl hu_pa
        · exact Or.inr (Or.inr ⟨i, hiU, hu_pa, hv_pa⟩)
    exact hvNotBase (dag_moralComp_adj_closed G U A C huBase hvU hvC hadj)
  exact
    { U₁ := U₁
      U₂ := U₂
      U₁_base := U₁_base
      disj := Finset.disjoint_sdiff_self_right
      union_eq := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
      base_sub := hBase_sub
      U₁_closed := by
        intro i hi j hj
        obtain ⟨hiU, u, huBase, hu_fam⟩ := Finset.mem_filter.mp hi
        have hjU : j ∈ U := by
          rcases Finset.mem_insert.mp hj with rfl | hj_pa
          · exact hiU
          · exact hU_closed i hiU j hj_pa
        by_contra hjNot
        exact hNoCross i hiU u hu_fam j hj huBase (Finset.mem_sdiff.mpr ⟨hjU, hjNot⟩)
      U₂_closed := by
        intro i hi j hj
        obtain ⟨hiU, hiNot⟩ := Finset.mem_sdiff.mp hi
        have hjU : j ∈ U := by
          rcases Finset.mem_insert.mp hj with rfl | hj_pa
          · exact hiU
          · exact hU_closed i hiU j hj_pa
        refine Finset.mem_sdiff.mpr ⟨hjU, fun hjBase => ?_⟩
        exact hiNot (Finset.mem_filter.mpr ⟨hiU, j, hjBase, hj⟩)
      A_sub := by
        intro a ha
        by_cases haC : a ∈ C
        · exact Finset.mem_union_right _ haC
        · exact Finset.mem_union_left _ (dag_subset_moralComp G U A C (Finset.mem_sdiff.mpr ⟨ha, haC⟩))
      B_sub := by
        intro b hb
        have hbU : b ∈ U := dag_subset_anc G _ (Finset.mem_union_left C (Finset.mem_union_right A hb))
        refine Finset.mem_sdiff.mpr ⟨hbU, fun hbBase => ?_⟩
        have hbC : b ∉ C := (Finset.mem_sdiff.mp (hBase_sub hbBase)).2
        exact Finset.disjoint_left.mp hsep hbBase (Finset.mem_sdiff.mpr ⟨hb, hbC⟩) }

/-- Product factorization of `dagEventProb` across a `MoralPartition` for any subgraph `G'`
(`∀ i, G'.pa i ⊆ G.pa i`) and local kernel family `ker'` on `G'`. -/
theorem dag_moralPartition_eventProb_sub_eq {n : ℕ} {V : Type} [Fintype V] [Nonempty V]
    (G G' : TopoDAG n)
    (ker' : (i : Fin n) → (Fin n → V) → FinDist V)
    (hloc' : ∀ i (a b : Fin n → V), (∀ j ∈ G'.pa i, a j = b j) → ker' i a = ker' i b)
    (hpa_sub : ∀ i, G'.pa i ⊆ G.pa i)
    (A B C : Finset (Fin n)) (mp : MoralPartition G A B C)
    (val : Fin n → V) (S S₁ S₂ : Finset (Fin n))
    (hSU : S ⊆ dagAnc G (A ∪ B ∪ C)) (hCS : C ⊆ S)
    (hS₁ : S₁ ⊆ mp.U₁_base ∪ C) (hS₂ : S₂ ⊆ dagAnc G (A ∪ B ∪ C) \ mp.U₁_base)
    (hSS : S = S₁ ∪ S₂) :
    dagEventProb (dagJointOfKer G' ker' hloc') S val =
      (∑ a₁ ∈ Finset.univ.filter (fun a₁ : Fin n → V =>
          (∀ i ∉ mp.U₁_base, a₁ i = val i) ∧ (∀ i ∈ S₁, a₁ i = val i)),
        ∏ i ∈ mp.U₁, (ker' i a₁).w (a₁ i)) *
      (∑ a₂ ∈ Finset.univ.filter (fun a₂ : Fin n → V =>
          (∀ i ∈ mp.U₁_base ∪ C ∪ (Finset.univ \ dagAnc G (A ∪ B ∪ C)), a₂ i = val i) ∧
          (∀ i ∈ S₂, a₂ i = val i)),
        ∏ i ∈ mp.U₂, (ker' i a₂).w (a₂ i)) := by
  let U := dagAnc G (A ∪ B ∪ C)
  have hU_closed : ∀ i ∈ U, ∀ j ∈ G'.pa i, j ∈ U :=
    fun i hi j hj => dag_pa_mem_anc G _ hi (hpa_sub i hj)
  let proj : (Fin n → V) → (Fin n → V) := fun a i => if i ∈ U then a i else val i
  let T := Finset.univ.filter (fun a₀ : Fin n → V => (∀ i ∉ U, a₀ i = val i) ∧ (∀ i ∈ S, a₀ i = val i))
  have hsum_all :
      dagEventProb (dagJointOfKer G' ker' hloc') S val =
        ∑ a ∈ T, ∏ i ∈ U, (ker' i a).w (a i) := by
    dsimp only [dagEventProb]
    rw [← Finset.sum_filter (p := fun a : Fin n → V => ∀ i ∈ S, a i = val i)]
    have hfib := Finset.sum_fiberwise
      (Finset.univ.filter (fun a : Fin n → V => ∀ i ∈ S, a i = val i))
      proj (fun a => (dagJointOfKer G' ker' hloc').w a)
    have himg : (Finset.univ.filter (fun a : Fin n → V => ∀ i ∈ S, a i = val i)).image proj = T := by
      ext a₀
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, T]
      constructor
      · rintro ⟨a, haS, rfl⟩
        refine ⟨fun i hi => if_neg hi, fun i hiS => ?_⟩
        by_cases hiU : i ∈ U
        · simp [proj, hiU, haS i hiS]
        · simp [proj, hiU]
      · rintro ⟨haU, haS⟩
        refine ⟨a₀, haS, ?_⟩
        ext i
        by_cases hiU : i ∈ U
        · simp [proj, hiU]
        · simp [proj, hiU, haU i hiU]
    rw [← hfib, himg]
    refine Finset.sum_congr rfl fun a₀ ha₀ => ?_
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at ha₀
    have hfilt_eq : (Finset.univ.filter (fun a : Fin n → V => ∀ i ∈ S, a i = val i)).filter
        (fun a => proj a = a₀) =
        Finset.univ.filter (fun a : Fin n → V => ∀ i ∈ U, a i = a₀ i) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, hproj⟩ i hiU
        have h := congr_fun hproj i
        simpa [proj, hiU] using h
      · intro haU
        refine ⟨fun i hiS => ?_, ?_⟩
        · rw [haU i (hSU hiS)]
          exact ha₀.2 i hiS
        · ext i
          by_cases hiU : i ∈ U
          · simp [proj, hiU, haU i hiU]
          · simp [proj, hiU, ha₀.1 i hiU]
    rw [hfilt_eq]
    exact dag_jointOfKer_anc_marginal G' ker' hloc' U hU_closed a₀
  let T₁ := Finset.univ.filter (fun a₁ : Fin n → V =>
      (∀ i ∉ mp.U₁_base, a₁ i = val i) ∧ (∀ i ∈ S₁, a₁ i = val i))
  let T₂ := Finset.univ.filter (fun a₂ : Fin n → V =>
      (∀ i ∈ mp.U₁_base ∪ C ∪ (Finset.univ \ U), a₂ i = val i) ∧
      (∀ i ∈ S₂, a₂ i = val i))
  have hprod_sum :
      (∑ a₁ ∈ T₁, ∏ i ∈ mp.U₁, (ker' i a₁).w (a₁ i)) *
        (∑ a₂ ∈ T₂, ∏ i ∈ mp.U₂, (ker' i a₂).w (a₂ i)) =
      ∑ p ∈ T₁ ×ˢ T₂,
        (∏ i ∈ mp.U₁, (ker' i p.1).w (p.1 i)) * (∏ i ∈ mp.U₂, (ker' i p.2).w (p.2 i)) := by
    rw [Finset.sum_product']
    calc (∑ a₁ ∈ T₁, ∏ i ∈ mp.U₁, (ker' i a₁).w (a₁ i)) *
          (∑ a₂ ∈ T₂, ∏ i ∈ mp.U₂, (ker' i a₂).w (a₂ i))
        = ∑ a₁ ∈ T₁, (∏ i ∈ mp.U₁, (ker' i a₁).w (a₁ i)) *
            ∑ a₂ ∈ T₂, ∏ i ∈ mp.U₂, (ker' i a₂).w (a₂ i) := Finset.sum_mul _ _ _
      _ = ∑ a₁ ∈ T₁, ∑ a₂ ∈ T₂,
            (∏ i ∈ mp.U₁, (ker' i a₁).w (a₁ i)) * (∏ i ∈ mp.U₂, (ker' i a₂).w (a₂ i)) :=
          Finset.sum_congr rfl fun a₁ _ => Finset.mul_sum _ _ _
  rw [hsum_all]
  change (∑ a ∈ T, ∏ i ∈ U, (ker' i a).w (a i)) =
    (∑ a₁ ∈ T₁, ∏ i ∈ mp.U₁, (ker' i a₁).w (a₁ i)) *
    (∑ a₂ ∈ T₂, ∏ i ∈ mp.U₂, (ker' i a₂).w (a₂ i))
  rw [hprod_sum]
  refine (Finset.sum_nbij'
    (fun (p : (Fin n → V) × (Fin n → V)) => dagSplice mp.U₁_base p.1 p.2)
    (fun (a : Fin n → V) =>
      (fun i => if i ∈ mp.U₁_base then a i else val i,
       fun i => if i ∈ mp.U₁_base then val i else a i))
    ?_ ?_ ?_ ?_ ?_).symm
  · rintro ⟨a₁, a₂⟩ hp
    obtain ⟨ha₁, ha₂⟩ := Finset.mem_product.mp hp
    simp only [T₁, T₂, Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun i hiU => ?_, fun i hiS => ?_⟩
    · have hiBase : i ∉ mp.U₁_base := fun h => hiU (Finset.mem_sdiff.mp (mp.base_sub h)).1
      simp only [dagSplice, hiBase, ↓reduceIte]
      exact ha₂.1 i (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiU⟩))
    · rw [hSS] at hiS
      rcases Finset.mem_union.mp hiS with hiS₁ | hiS₂
      · by_cases hiBase : i ∈ mp.U₁_base
        · simp only [dagSplice, hiBase, ↓reduceIte]
          exact ha₁.2 i hiS₁
        · have hiC : i ∈ C := by
            rcases Finset.mem_union.mp (hS₁ hiS₁) with h | h
            · exact absurd h hiBase
            · exact h
          simp only [dagSplice, hiBase, ↓reduceIte]
          exact ha₂.1 i (Finset.mem_union_left _ (Finset.mem_union_right _ hiC))
      · have hiNotBase : i ∉ mp.U₁_base := (Finset.mem_sdiff.mp (hS₂ hiS₂)).2
        simp only [dagSplice, hiNotBase, ↓reduceIte]
        exact ha₂.2 i hiS₂
  · intro a ha
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · simp only [T₁, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun i hi => by simp [hi], fun i hiS₁ => ?_⟩
      by_cases hiBase : i ∈ mp.U₁_base
      · simp only [hiBase, ↓reduceIte]
        exact ha.2 i (hSS ▸ Finset.mem_union_left _ hiS₁)
      · simp [hiBase]
    · simp only [T₂, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun i hi => ?_, fun i hiS₂ => ?_⟩
      · rcases Finset.mem_union.mp hi with hiBC | hiOut
        · rcases Finset.mem_union.mp hiBC with hiBase | hiC
          · simp [hiBase]
          · have hiNotBase : i ∉ mp.U₁_base := fun h => (Finset.mem_sdiff.mp (mp.base_sub h)).2 hiC
            simp only [hiNotBase, ↓reduceIte]
            exact ha.2 i (hCS hiC)
        · have hiU : i ∉ U := (Finset.mem_sdiff.mp hiOut).2
          have hiNotBase : i ∉ mp.U₁_base := fun h => hiU (Finset.mem_sdiff.mp (mp.base_sub h)).1
          simp only [hiNotBase, ↓reduceIte]
          exact ha.1 i hiU
      · have hiNotBase : i ∉ mp.U₁_base := (Finset.mem_sdiff.mp (hS₂ hiS₂)).2
        simp only [hiNotBase, ↓reduceIte]
        exact ha.2 i (hSS ▸ Finset.mem_union_right _ hiS₂)
  · rintro ⟨a₁, a₂⟩ hp
    obtain ⟨ha₁, ha₂⟩ := Finset.mem_product.mp hp
    simp only [T₁, T₂, Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
    ext i
    · by_cases hiBase : i ∈ mp.U₁_base
      · simp [dagSplice, hiBase]
      · simp [hiBase, ha₁.1 i hiBase]
    · by_cases hiBase : i ∈ mp.U₁_base
      · simp [hiBase, ha₂.1 i (Finset.mem_union_left _ (Finset.mem_union_left _ hiBase))]
      · simp [dagSplice, hiBase]
  · intro a _
    ext i
    by_cases hiBase : i ∈ mp.U₁_base <;> simp [dagSplice, hiBase]
  · rintro ⟨a₁, a₂⟩ hp
    obtain ⟨ha₁, ha₂⟩ := Finset.mem_product.mp hp
    simp only [T₁, T₂, Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
    have hsplit : ∏ i ∈ U, (ker' i (dagSplice mp.U₁_base a₁ a₂)).w ((dagSplice mp.U₁_base a₁ a₂) i) =
        (∏ i ∈ mp.U₁, (ker' i (dagSplice mp.U₁_base a₁ a₂)).w ((dagSplice mp.U₁_base a₁ a₂) i)) *
        (∏ i ∈ mp.U₂, (ker' i (dagSplice mp.U₁_base a₁ a₂)).w ((dagSplice mp.U₁_base a₁ a₂) i)) := by
      rw [← mp.union_eq, Finset.prod_union mp.disj]
    rw [hsplit]
    congr 1
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hiSub := mp.U₁_closed i hi
      have hval_eq : (dagSplice mp.U₁_base a₁ a₂) i = a₁ i := by
        by_cases hiBase : i ∈ mp.U₁_base
        · simp [dagSplice, hiBase]
        · have hiC : i ∈ C := by
            rcases Finset.mem_union.mp (hiSub (Finset.mem_insert_self i _)) with h | h
            · exact absurd h hiBase
            · exact h
          simp only [dagSplice, hiBase, ↓reduceIte]
          rw [ha₂.1 i (Finset.mem_union_left _ (Finset.mem_union_right _ hiC)), ha₁.1 i hiBase]
      have hker_eq : ker' i (dagSplice mp.U₁_base a₁ a₂) = ker' i a₁ := by
        refine hloc' i _ _ fun j hj => ?_
        have hjSub := hiSub (Finset.mem_insert_of_mem (hpa_sub i hj))
        by_cases hjBase : j ∈ mp.U₁_base
        · simp [dagSplice, hjBase]
        · have hjC : j ∈ C := by
            rcases Finset.mem_union.mp hjSub with h | h
            · exact absurd h hjBase
            · exact h
          simp only [dagSplice, hjBase, ↓reduceIte]
          rw [ha₂.1 j (Finset.mem_union_left _ (Finset.mem_union_right _ hjC)), ha₁.1 j hjBase]
      rw [hval_eq, hker_eq]
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hiSub := mp.U₂_closed i hi
      have hiNotBase : i ∉ mp.U₁_base :=
        (Finset.mem_sdiff.mp (hiSub (Finset.mem_insert_self i _))).2
      have hval_eq : (dagSplice mp.U₁_base a₁ a₂) i = a₂ i := by
        simp [dagSplice, hiNotBase]
      have hker_eq : ker' i (dagSplice mp.U₁_base a₁ a₂) = ker' i a₂ := by
        refine hloc' i _ _ fun j hj => ?_
        have hjNotBase : j ∉ mp.U₁_base :=
          (Finset.mem_sdiff.mp (hiSub (Finset.mem_insert_of_mem (hpa_sub i hj)))).2
        simp [dagSplice, hjNotBase]
      rw [hval_eq, hker_eq]

/-- **Global Markov Conditional Independence (`dag_moralSep_factor`):**
Moral separation in the ancestral subgraph implies `P(A, B, C) * P(C) = P(A, C) * P(B, C)`. -/
theorem dag_moralSep_factor {n : ℕ} {V : Type} [Fintype V] [Nonempty V]
    (G : TopoDAG n) (ker : (i : Fin n) → (Fin n → V) → FinDist V)
    (hloc : ∀ i (a b : Fin n → V), (∀ j ∈ G.pa i, a j = b j) → ker i a = ker i b)
    (A B C : Finset (Fin n)) (hsep : dagMoralSep G A B C) (val : Fin n → V) :
    dagEventProb (dagJointOfKer G ker hloc) (A ∪ B ∪ C) val *
      dagEventProb (dagJointOfKer G ker hloc) C val =
    dagEventProb (dagJointOfKer G ker hloc) (A ∪ C) val *
      dagEventProb (dagJointOfKer G ker hloc) (B ∪ C) val := by
  let mp := dag_moralPartition G A B C hsep
  have hC_sub : C ⊆ mp.U₁_base ∪ C := Finset.subset_union_right
  have hAC_sub : A ∪ C ⊆ mp.U₁_base ∪ C := Finset.union_subset mp.A_sub Finset.subset_union_right
  have hU_sub : ∀ S : Finset (Fin n), S ⊆ A ∪ B ∪ C → S ⊆ dagAnc G (A ∪ B ∪ C) :=
    fun S h => h.trans (dag_subset_anc G _)
  have hABC := dag_moralPartition_eventProb_sub_eq G G ker hloc (fun _ => Finset.Subset.rfl)
    A B C mp val (A ∪ B ∪ C) (A ∪ C) B
    (hU_sub _ Finset.Subset.rfl) Finset.subset_union_right hAC_sub mp.B_sub (by
      ext i; simp only [Finset.mem_union]; tauto)
  have hAC := dag_moralPartition_eventProb_sub_eq G G ker hloc (fun _ => Finset.Subset.rfl)
    A B C mp val (A ∪ C) (A ∪ C) ∅
    (hU_sub _ (by intro i hi; simp_all)) Finset.subset_union_right hAC_sub (Finset.empty_subset _)
    (Finset.union_empty _).symm
  have hBC := dag_moralPartition_eventProb_sub_eq G G ker hloc (fun _ => Finset.Subset.rfl)
    A B C mp val (B ∪ C) C B
    (hU_sub _ (by intro i hi; simp_all)) Finset.subset_union_right hC_sub mp.B_sub
    (Finset.union_comm B C)
  have hC := dag_moralPartition_eventProb_sub_eq G G ker hloc (fun _ => Finset.Subset.rfl)
    A B C mp val C C ∅
    (hU_sub _ Finset.subset_union_right) Finset.Subset.rfl hC_sub (Finset.empty_subset _)
    (Finset.union_empty _).symm
  rw [hABC, hC, hAC, hBC]
  ring

/-- **Global Markov Theorem (`dag_dSep_factor`):**
D-separation `dagDSep G A B C` implies `P(A, B, C) * P(C) = P(A, C) * P(B, C)`. -/
theorem dag_dSep_factor {n : ℕ} {V : Type} [Fintype V] [Nonempty V]
    (G : TopoDAG n) (ker : (i : Fin n) → (Fin n → V) → FinDist V)
    (hloc : ∀ i (a b : Fin n → V), (∀ j ∈ G.pa i, a j = b j) → ker i a = ker i b)
    (A B C : Finset (Fin n)) (hdsep : dagDSep G A B C) (val : Fin n → V) :
    dagEventProb (dagJointOfKer G ker hloc) (A ∪ B ∪ C) val *
      dagEventProb (dagJointOfKer G ker hloc) C val =
    dagEventProb (dagJointOfKer G ker hloc) (A ∪ C) val *
      dagEventProb (dagJointOfKer G ker hloc) (B ∪ C) val :=
  dag_moralSep_factor G ker hloc A B C (dag_dSep_implies_moralSep G A B C hdsep) val

/-- **Kernel-Modification Ratio Invariance under `dagMoralSep`:**
Replacing structural kernels ONLY at nodes inside `B` (disjoint from `C`, while only shrinking
parents at `B`) preserves the `U₁` factor of `MoralPartition G A B C` and yields
`P'(A ∪ C) * P(C) = P(A ∪ C) * P'(C)`. -/
theorem dag_moralSep_kernel_mod_factor {n : ℕ} {V : Type} [Fintype V] [Nonempty V]
    (G G' : TopoDAG n)
    (ker ker' : (i : Fin n) → (Fin n → V) → FinDist V)
    (hloc : ∀ i (a b : Fin n → V), (∀ j ∈ G.pa i, a j = b j) → ker i a = ker i b)
    (hloc' : ∀ i (a b : Fin n → V), (∀ j ∈ G'.pa i, a j = b j) → ker' i a = ker' i b)
    (A B C : Finset (Fin n)) (hDisjBC : Disjoint B C) (hsep : dagMoralSep G A B C)
    (hpa_sub : ∀ i, G'.pa i ⊆ G.pa i)
    (hmod : ∀ i, i ∉ B → ker' i = ker i)
    (val : Fin n → V) :
    dagEventProb (dagJointOfKer G' ker' hloc') (A ∪ C) val *
      dagEventProb (dagJointOfKer G ker hloc) C val =
    dagEventProb (dagJointOfKer G ker hloc) (A ∪ C) val *
      dagEventProb (dagJointOfKer G' ker' hloc') C val := by
  let mp := dag_moralPartition G A B C hsep
  have hDisj_U₁_B : Disjoint mp.U₁ B := by
    rw [Finset.disjoint_left]
    intro i hiU₁ hiB
    have hi_in_base_or_C : i ∈ mp.U₁_base ∪ C := mp.U₁_closed i hiU₁ (Finset.mem_insert_self i _)
    have hiNotBase : i ∉ mp.U₁_base := (Finset.mem_sdiff.mp (mp.B_sub hiB)).2
    have hiC : i ∈ C := by
      rcases Finset.mem_union.mp hi_in_base_or_C with h | h
      · exact absurd h hiNotBase
      · exact h
    exact Finset.disjoint_left.mp hDisjBC hiB hiC
  have hker_U₁_eq : ∀ a₁ : Fin n → V,
      ∏ i ∈ mp.U₁, (ker' i a₁).w (a₁ i) = ∏ i ∈ mp.U₁, (ker i a₁).w (a₁ i) := by
    intro a₁
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [hmod i (Finset.disjoint_left.mp hDisj_U₁_B hi)]
  have hC_sub : C ⊆ mp.U₁_base ∪ C := Finset.subset_union_right
  have hAC_sub : A ∪ C ⊆ mp.U₁_base ∪ C := Finset.union_subset mp.A_sub Finset.subset_union_right
  have hU_sub : ∀ S : Finset (Fin n), S ⊆ A ∪ B ∪ C → S ⊆ dagAnc G (A ∪ B ∪ C) :=
    fun S h => h.trans (dag_subset_anc G _)
  have hAC := dag_moralPartition_eventProb_sub_eq G G ker hloc (fun _ => Finset.Subset.rfl)
    A B C mp val (A ∪ C) (A ∪ C) ∅
    (hU_sub _ (by intro i hi; simp_all)) Finset.subset_union_right hAC_sub (Finset.empty_subset _)
    (Finset.union_empty _).symm
  have hC := dag_moralPartition_eventProb_sub_eq G G ker hloc (fun _ => Finset.Subset.rfl)
    A B C mp val C C ∅
    (hU_sub _ Finset.subset_union_right) Finset.Subset.rfl hC_sub (Finset.empty_subset _)
    (Finset.union_empty _).symm
  have hAC' := dag_moralPartition_eventProb_sub_eq G G' ker' hloc' hpa_sub
    A B C mp val (A ∪ C) (A ∪ C) ∅
    (hU_sub _ (by intro i hi; simp_all)) Finset.subset_union_right hAC_sub (Finset.empty_subset _)
    (Finset.union_empty _).symm
  have hC' := dag_moralPartition_eventProb_sub_eq G G' ker' hloc' hpa_sub
    A B C mp val C C ∅
    (hU_sub _ Finset.subset_union_right) Finset.Subset.rfl hC_sub (Finset.empty_subset _)
    (Finset.union_empty _).symm
  rw [hAC, hC, hAC', hC']
  simp_rw [hker_U₁_eq]
  ring

/-! ## Part 3: Soundness of Pearl's Do-Calculus Rules 1–3 -/

/-- **Pearl Do-Calculus Rule 1 (Product Form):**
If `(Y ⊥ Z | X, W)_{G_{\overline{X}}}`, then under `do(X := val)`,
`P_{do(x)}(Y, Z, W) * P_{do(x)}(W) = P_{do(x)}(Y, W) * P_{do(x)}(Z, W)`. -/
theorem doCalc_rule1_factor {n : ℕ} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (M : FinDAGSCM n V) (X Y Z W : Finset (Fin n))
    (hdsep : dagDSep (dagMutilateIn M.dag X) Y Z (X ∪ W)) (val : Fin n → V) :
    dagEventProb (dagDoDist M X val) (Y ∪ Z ∪ W) val *
      dagEventProb (dagDoDist M X val) W val =
    dagEventProb (dagDoDist M X val) (Y ∪ W) val *
      dagEventProb (dagDoDist M X val) (Z ∪ W) val := by
  have hfac := dag_dSep_factor (dagMutilateIn M.dag X)
    (dagDoKernel M.ker (dagDoAssign X val)) (dag_doKernel_local M X val) Y Z (X ∪ W) hdsep val
  have h1 : Y ∪ Z ∪ (X ∪ W) = X ∪ (Y ∪ Z ∪ W) := by ext i; simp only [Finset.mem_union]; tauto
  have h2 : Y ∪ (X ∪ W) = X ∪ (Y ∪ W) := by ext i; simp only [Finset.mem_union]; tauto
  have h3 : Z ∪ (X ∪ W) = X ∪ (Z ∪ W) := by ext i; simp only [Finset.mem_union]; tauto
  change dagEventProb (dagDoDist M X val) (Y ∪ Z ∪ (X ∪ W)) val *
      dagEventProb (dagDoDist M X val) (X ∪ W) val =
    dagEventProb (dagDoDist M X val) (Y ∪ (X ∪ W)) val *
      dagEventProb (dagDoDist M X val) (Z ∪ (X ∪ W)) val at hfac
  rw [h1, h2, h3, dag_doDist_restrict_X, dag_doDist_restrict_X,
    dag_doDist_restrict_X, dag_doDist_restrict_X] at hfac
  exact hfac

/-- **Pearl Do-Calculus Rule 1 (Insertion/Deletion of Observations):**
If `(Y ⊥ Z | X, W)_{G_{\overline{X}}}` and `P_{do(x)}(Z, W) > 0`, then
`P_{do(x)}(Y | Z, W) = P_{do(x)}(Y | W)`. -/
theorem doCalc_rule1_sound {n : ℕ} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (M : FinDAGSCM n V) (X Y Z W : Finset (Fin n))
    (hdsep : dagDSep (dagMutilateIn M.dag X) Y Z (X ∪ W)) (val : Fin n → V)
    (hpos : 0 < dagEventProb (dagDoDist M X val) (Z ∪ W) val) :
    dagCondProb (dagDoDist M X val) Y (Z ∪ W) val =
      dagCondProb (dagDoDist M X val) Y W val := by
  have hW_pos : 0 < dagEventProb (dagDoDist M X val) W val :=
    lt_of_lt_of_le hpos (dag_eventProb_mono _ Finset.subset_union_right val)
  have hfac := doCalc_rule1_factor M X Y Z W hdsep val
  dsimp only [dagCondProb]
  rw [show Y ∪ (Z ∪ W) = Y ∪ Z ∪ W by ext i; simp only [Finset.mem_union]; tauto]
  exact (div_eq_div_iff hpos.ne' hW_pos.ne').mpr hfac

/-- **Pearl Do-Calculus Rule 2 (Product Form):**
If `X, Y, W` are disjoint from `Z` and `(Y ⊥ Z | X, W)_{G_{\overline{X}, \underline{Z}}}`, then
`P_{do(x)}(Y, Z, W) * P_{do(x, z)}(W) = P_{do(x, z)}(Y, W) * P_{do(x)}(Z, W)`. -/
theorem doCalc_rule2_factor {n : ℕ} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (M : FinDAGSCM n V) (X Y Z W : Finset (Fin n))
    (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z) (hWZ : Disjoint W Z)
    (hdsep : dagDSep (dagMutilateOut (dagMutilateIn M.dag X) Z) Y Z (X ∪ W))
    (val : Fin n → V) :
    dagEventProb (dagDoDist M X val) (Y ∪ Z ∪ W) val *
      dagEventProb (dagDoDist M (X ∪ Z) val) W val =
    dagEventProb (dagDoDist M (X ∪ Z) val) (Y ∪ W) val *
      dagEventProb (dagDoDist M X val) (Z ∪ W) val := by
  let G' := dagMutilateOut (dagMutilateIn M.dag X) Z
  let overrideZ : (Fin n → V) → (Fin n → V) := fun a i => if i ∈ Z then val i else a i
  let ker' : (i : Fin n) → (Fin n → V) → FinDist V :=
    fun i a => dagDoKernel M.ker (dagDoAssign X val) i (overrideZ a)
  have hloc' : ∀ i (a b : Fin n → V), (∀ j ∈ G'.pa i, a j = b j) → ker' i a = ker' i b := by
    intro i a b hpa
    dsimp only [ker', dagDoKernel, dagDoAssign]
    by_cases hiX : i ∈ X
    · simp [hiX]
    · simp only [hiX, ↓reduceIte]
      refine M.local_pa i _ _ fun j hj => ?_
      by_cases hjZ : j ∈ Z
      · simp [overrideZ, hjZ]
      · have hjG' : j ∈ G'.pa i := by
          dsimp only [G', dagMutilateOut, dagMutilateIn]
          exact Finset.mem_sdiff.mpr ⟨by simp [hiX, hj], hjZ⟩
        simp [overrideZ, hjZ, hpa j hjG']
  let P' := dagJointOfKer G' ker' hloc'
  have hP'_restrict_X : ∀ S : Finset (Fin n),
      dagEventProb P' (X ∪ S) val = dagEventProb P' S val := by
    intro S
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases haX : ∀ i ∈ X, a i = val i
    · have hiff : (∀ i ∈ X ∪ S, a i = val i) ↔ (∀ i ∈ S, a i = val i) := by
        simp [Finset.mem_union, haX]
      simp [hiff]
    · rw [if_neg (fun h => haX fun i hi => h i (Finset.mem_union_left S hi))]
      split_ifs with hS
      · obtain ⟨i₀, hi₀X, hi₀ne⟩ := not_forall.mp haX
        obtain ⟨hi₀m, hne⟩ := not_imp.mp hi₀ne
        have hw0 : P'.w a = 0 := by
          dsimp only [P', dagJointOfKer]
          refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          simp [ker', dagDoKernel, dagDoAssign, hi₀m, diracDist, FiniteProb.diracDist, hne]
        exact hw0.symm
      · rfl
  have hP'_eq_Px_of_Z : ∀ S : Finset (Fin n), Z ⊆ S →
      dagEventProb P' S val = dagEventProb (dagDoDist M X val) S val := by
    intro S hZS
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with haS
    · have hov : overrideZ a = a := by
        ext i
        by_cases hiZ : i ∈ Z
        · simp [overrideZ, hiZ, haS i (hZS hiZ)]
        · simp [overrideZ, hiZ]
      dsimp only [P', dagDoDist, dagJointOfKer]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [ker', hov]
    · rfl
  have hP'_eq_Pxz_of_disj : ∀ S : Finset (Fin n), Disjoint S Z →
      dagEventProb P' S val = dagEventProb (dagDoDist M (X ∪ Z) val) S val := by
    intro S hSZ
    let U' : Finset (Fin n) := Finset.univ \ Z
    have hU'_closed : ∀ i ∈ U', ∀ j ∈ G'.pa i, j ∈ U' := by
      intro i _ j hj
      dsimp only [G', dagMutilateOut] at hj
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, (Finset.mem_sdiff.mp hj).2⟩
    let projZ : (Fin n → V) → (Fin n → V) := fun a i => if i ∈ Z then val i else a i
    let TZ := Finset.univ.filter (fun a₀ : Fin n → V =>
        (∀ i ∈ Z, a₀ i = val i) ∧ (∀ i ∈ S, a₀ i = val i))
    have hsum_P' : dagEventProb P' S val =
        ∑ a₀ ∈ TZ, ∏ i ∈ U', (ker' i a₀).w (a₀ i) := by
      dsimp only [dagEventProb]
      rw [← Finset.sum_filter (p := fun a : Fin n → V => ∀ i ∈ S, a i = val i)]
      have hfib := Finset.sum_fiberwise
        (Finset.univ.filter (fun a : Fin n → V => ∀ i ∈ S, a i = val i)) projZ P'.w
      have himg : (Finset.univ.filter (fun a : Fin n → V => ∀ i ∈ S, a i = val i)).image projZ = TZ := by
        ext a₀
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, TZ]
        constructor
        · rintro ⟨a, haS, rfl⟩
          refine ⟨fun i hi => if_pos hi, fun i hiS => ?_⟩
          have hiZ : i ∉ Z := Finset.disjoint_left.mp hSZ hiS
          simp [projZ, hiZ, haS i hiS]
        · rintro ⟨haZ, haS⟩
          refine ⟨a₀, haS, ?_⟩
          ext i
          by_cases hiZ : i ∈ Z
          · simp [projZ, hiZ, haZ i hiZ]
          · simp [projZ, hiZ]
      rw [← hfib, himg]
      refine Finset.sum_congr rfl fun a₀ ha₀ => ?_
      simp only [TZ, Finset.mem_filter, Finset.mem_univ, true_and] at ha₀
      have hfilt_eq : (Finset.univ.filter (fun a : Fin n → V => ∀ i ∈ S, a i = val i)).filter
          (fun a => projZ a = a₀) =
          Finset.univ.filter (fun a : Fin n → V => ∀ i ∈ U', a i = a₀ i) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, hproj⟩ i hiU
          have hiZ : i ∉ Z := (Finset.mem_sdiff.mp hiU).2
          have h := congr_fun hproj i
          simpa [projZ, hiZ] using h
        · intro haU
          refine ⟨fun i hiS => ?_, ?_⟩
          · have hiU : i ∈ U' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, Finset.disjoint_left.mp hSZ hiS⟩
            rw [haU i hiU]
            exact ha₀.2 i hiS
          · ext i
            by_cases hiZ : i ∈ Z
            · simp [projZ, hiZ, ha₀.1 i hiZ]
            · have hiU : i ∈ U' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiZ⟩
              simp [projZ, hiZ, haU i hiU]
      rw [hfilt_eq]
      exact dag_jointOfKer_anc_marginal G' ker' hloc' U' hU'_closed a₀
    have hsum_Pxz : dagEventProb (dagDoDist M (X ∪ Z) val) S val =
        ∑ a₀ ∈ TZ, ∏ i ∈ U', (ker' i a₀).w (a₀ i) := by
      dsimp only [dagEventProb]
      rw [← Finset.sum_filter (p := fun a : Fin n → V => ∀ i ∈ S, a i = val i)]
      have hsub : TZ ⊆ Finset.univ.filter (fun a : Fin n → V => ∀ i ∈ S, a i = val i) := by
        intro a ha
        simp only [TZ, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        exact ha.2
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun a₀ ha₀ => ?_
        simp only [TZ, Finset.mem_filter, Finset.mem_univ, true_and] at ha₀
        have hov : overrideZ a₀ = a₀ := by
          ext i
          by_cases hiZ : i ∈ Z
          · simp [overrideZ, hiZ, ha₀.1 i hiZ]
          · simp [overrideZ, hiZ]
        dsimp only [dagDoDist, dagJointOfKer]
        have hpart : (Finset.univ : Finset (Fin n)) = U' ∪ Z := by
          ext i; simp only [U', Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
        have hdisj_UZ : Disjoint U' Z := Finset.disjoint_sdiff_self_left
        rw [hpart, Finset.prod_union hdisj_UZ]
        have hZ_one : ∏ i ∈ Z, (dagDoKernel M.ker (dagDoAssign (X ∪ Z) val) i a₀).w (a₀ i) = 1 := by
          refine Finset.prod_eq_one fun i hiZ => ?_
          simp [dagDoKernel, dagDoAssign, hiZ, diracDist, FiniteProb.diracDist, ha₀.1 i hiZ]
        rw [hZ_one, mul_one]
        refine Finset.prod_congr rfl fun i hiU => ?_
        have hiZ : i ∉ Z := (Finset.mem_sdiff.mp hiU).2
        simp [ker', hov, dagDoKernel, dagDoAssign, hiZ]
      · intro a ha haTZ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, TZ] at ha haTZ
        have hnotZ : ¬ ∀ i ∈ Z, a i = val i := fun h => haTZ ⟨h, ha⟩
        obtain ⟨i₀, hi₀⟩ := not_forall.mp hnotZ
        obtain ⟨hi₀Z, hne⟩ := not_imp.mp hi₀
        dsimp only [dagDoDist, dagJointOfKer]
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        simp [dagDoKernel, dagDoAssign, hi₀Z, diracDist, FiniteProb.diracDist, hne]
    rw [hsum_P', hsum_Pxz]
  have hfac := dag_dSep_factor G' ker' hloc' Y Z (X ∪ W) hdsep val
  have h1 : Y ∪ Z ∪ (X ∪ W) = X ∪ (Y ∪ Z ∪ W) := by ext i; simp only [Finset.mem_union]; tauto
  have h2 : Y ∪ (X ∪ W) = X ∪ (Y ∪ W) := by ext i; simp only [Finset.mem_union]; tauto
  have h3 : Z ∪ (X ∪ W) = X ∪ (Z ∪ W) := by ext i; simp only [Finset.mem_union]; tauto
  change dagEventProb P' (Y ∪ Z ∪ (X ∪ W)) val * dagEventProb P' (X ∪ W) val =
    dagEventProb P' (Y ∪ (X ∪ W)) val * dagEventProb P' (Z ∪ (X ∪ W)) val at hfac
  rw [h1, h2, h3, hP'_restrict_X, hP'_restrict_X, hP'_restrict_X, hP'_restrict_X] at hfac
  rw [hP'_eq_Px_of_Z (Y ∪ Z ∪ W) (Finset.subset_union_right.trans Finset.subset_union_left),
    hP'_eq_Px_of_Z (Z ∪ W) Finset.subset_union_left,
    hP'_eq_Pxz_of_disj (Y ∪ W) (Finset.disjoint_union_left.mpr ⟨hYZ, hWZ⟩),
    hP'_eq_Pxz_of_disj W hWZ] at hfac
  exact hfac

/-- **Pearl Do-Calculus Rule 2 (Action/Observation Exchange):**
If `(Y ⊥ Z | X, W)_{G_{\overline{X}, \underline{Z}}}` and `P_{do(x)}(Z, W) > 0`, `P_{do(x, z)}(W) > 0`,
then `P_{do(x)}(Y | Z, W) = P_{do(x, z)}(Y | W)`. -/
theorem doCalc_rule2_sound {n : ℕ} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (M : FinDAGSCM n V) (X Y Z W : Finset (Fin n))
    (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z) (hWZ : Disjoint W Z)
    (hdsep : dagDSep (dagMutilateOut (dagMutilateIn M.dag X) Z) Y Z (X ∪ W))
    (val : Fin n → V)
    (hpos : 0 < dagEventProb (dagDoDist M X val) (Z ∪ W) val)
    (hpos_xz : 0 < dagEventProb (dagDoDist M (X ∪ Z) val) W val) :
    dagCondProb (dagDoDist M X val) Y (Z ∪ W) val =
      dagCondProb (dagDoDist M (X ∪ Z) val) Y W val := by
  have hfac := doCalc_rule2_factor M X Y Z W hXZ hYZ hWZ hdsep val
  dsimp only [dagCondProb]
  rw [show Y ∪ (Z ∪ W) = Y ∪ Z ∪ W by ext i; simp only [Finset.mem_union]; tauto]
  exact (div_eq_div_iff hpos.ne' hpos_xz.ne').mpr hfac

/-- **Pearl Do-Calculus Rule 3 (Product Form):**
With `ZW := Z \ Anc_{G_{\overline{X}}}(W)`, if `(Y ⊥ Z | X, W)_{G_{\overline{X}, \overline{ZW}}}`,
then `P_{do(x, z)}(Y, W) * P_{do(x)}(W) = P_{do(x)}(Y, W) * P_{do(x, z)}(W)`. -/
theorem doCalc_rule3_factor {n : ℕ} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (M : FinDAGSCM n V) (X Y Z W : Finset (Fin n))
    (hXY : Disjoint X Y) (hXZ : Disjoint X Z)
    (hYW : Disjoint Y W) (hWZ : Disjoint W Z)
    (hdsep : dagDSep (dagMutilateIn M.dag (X ∪ Z.filter (fun z => z ∉ dagAnc (dagMutilateIn M.dag X) W)))
      Y Z (X ∪ W))
    (val : Fin n → V) :
    dagEventProb (dagDoDist M (X ∪ Z) val) (Y ∪ W) val *
      dagEventProb (dagDoDist M X val) W val =
    dagEventProb (dagDoDist M X val) (Y ∪ W) val *
      dagEventProb (dagDoDist M (X ∪ Z) val) W val := by
  let Gx := dagMutilateIn M.dag X
  let ZW := Z.filter (fun z => z ∉ dagAnc Gx W)
  let G' := dagMutilateIn M.dag (X ∪ ZW)
  have hDisj_ZW_anc : Disjoint ZW (dagAnc Gx (Y ∪ W)) := by
    rw [Finset.disjoint_left]
    intro z₁ hz₁ hanc
    have hz₁_Z : z₁ ∈ Z := (Finset.mem_filter.mp hz₁).1
    have hz₁_notW : z₁ ∉ dagAnc Gx W := (Finset.mem_filter.mp hz₁).2
    have hz₁_notX : z₁ ∉ X := Finset.disjoint_right.mp hXZ hz₁_Z
    have hz₁_Y : z₁ ∈ dagAnc Gx Y := by
      rw [dag_anc_union] at hanc
      rcases Finset.mem_union.mp hanc with hY | hW
      · exact hY
      · exact absurd hW hz₁_notW
    have hk : ∀ k, ∀ v ∈ (dagAncStep Gx)^[k] Y, v ∉ dagAnc Gx W → v ∉ X →
        ActiveState G' Y (X ∪ W) false v ∨ ∃ z' ∈ ZW, ∃ d : Bool, ActiveState G' Y (X ∪ W) d z' := by
      intro k
      induction k with
      | zero =>
        intro v hv hvW hvX
        have hvW' : v ∉ W := fun h => hvW (dag_subset_anc Gx W h)
        exact Or.inl (.base hv (fun h => by rcases Finset.mem_union.mp h with h1 | h2 <;> contradiction))
      | succ k ih =>
        intro v hv hvW hvX
        rw [Function.iterate_succ_apply'] at hv
        rcases Finset.mem_union.mp hv with hv_prev | hv_new
        · exact ih v hv_prev hvW hvX
        · obtain ⟨w, hw, hvw⟩ := Finset.mem_biUnion.mp hv_new
          have hwW : w ∉ dagAnc Gx W := fun hmem => hvW (dag_pa_mem_anc Gx W hmem hvw)
          have hwX : w ∉ X := by
            intro hwX'
            dsimp only [Gx, dagMutilateIn] at hvw
            simp [hwX'] at hvw
          rcases ih w hw hwW hwX with hact_w | hwin
          · by_cases hwZW : w ∈ ZW
            · exact Or.inr ⟨w, hwZW, false, hact_w⟩
            · have hvw' : v ∈ G'.pa w := by
                dsimp only [G', Gx, dagMutilateIn] at hvw ⊢
                simp only [Finset.mem_union, hwX, hwZW, or_self, ↓reduceIte] at hvw ⊢
                exact hvw
              have hvXW : v ∉ X ∪ W := by
                intro hmem
                rcases Finset.mem_union.mp hmem with h1 | h2
                · exact hvX h1
                · exact hvW (dag_subset_anc Gx W h2)
              exact Or.inl (.bwd_from_out hact_w hvw' hvXW)
          · exact Or.inr hwin
    rcases hk n z₁ hz₁_Y hz₁_notW hz₁_notX with hact | ⟨z', hz'ZW, d, hact⟩
    · exact hdsep z₁ hz₁_Z false hact
    · exact hdsep z' (Finset.mem_filter.mp hz'ZW).1 d hact
  -- Step 1: P_{X ∪ ZW} agrees with P_X on `U₀ := dagAnc Gx (Y ∪ W)`.
  let U₀ := dagAnc Gx (Y ∪ W)
  have hStep1 : ∀ S : Finset (Fin n), S ⊆ U₀ →
      dagEventProb (dagDoDist M (X ∪ ZW) val) S val = dagEventProb (dagDoDist M X val) S val := by
    intro S hSU₀
    have hU₀_Gx : ∀ i ∈ U₀, ∀ j ∈ Gx.pa i, j ∈ U₀ := fun i hi j hj => dag_pa_mem_anc Gx _ hi hj
    have hU₀_G' : ∀ i ∈ U₀, ∀ j ∈ G'.pa i, j ∈ U₀ := by
      intro i hi j hj
      refine hU₀_Gx i hi j ?_
      dsimp only [G', Gx, dagMutilateIn] at hj ⊢
      split_ifs at hj with hXZ_i hX_i
      · exact absurd hj (Finset.notMem_empty j)
      · exact absurd (Finset.mem_union_left ZW hX_i) hXZ_i
      · exact hj
    let proj : (Fin n → V) → (Fin n → V) := fun a i => if i ∈ U₀ then a i else val i
    let T := Finset.univ.filter (fun a₀ : Fin n → V => (∀ i ∉ U₀, a₀ i = val i) ∧ (∀ i ∈ S, a₀ i = val i))
    have hrew : ∀ (G_k : TopoDAG n) (ker_k : (i : Fin n) → (Fin n → V) → FinDist V)
        (hloc_k : ∀ i (a b : Fin n → V), (∀ j ∈ G_k.pa i, a j = b j) → ker_k i a = ker_k i b),
        (∀ i ∈ U₀, ∀ j ∈ G_k.pa i, j ∈ U₀) →
        dagEventProb (dagJointOfKer G_k ker_k hloc_k) S val =
          ∑ a₀ ∈ T, ∏ i ∈ U₀, (ker_k i a₀).w (a₀ i) := by
      intro G_k ker_k hloc_k hclosed_k
      dsimp only [dagEventProb]
      rw [← Finset.sum_filter (p := fun a : Fin n → V => ∀ i ∈ S, a i = val i)]
      have hfib := Finset.sum_fiberwise
        (Finset.univ.filter (fun a : Fin n → V => ∀ i ∈ S, a i = val i))
        proj (fun a => (dagJointOfKer G_k ker_k hloc_k).w a)
      have himg : (Finset.univ.filter (fun a : Fin n → V => ∀ i ∈ S, a i = val i)).image proj = T := by
        ext a₀
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, T]
        constructor
        · rintro ⟨a, haS, rfl⟩
          refine ⟨fun i hi => if_neg hi, fun i hiS => ?_⟩
          by_cases hiU : i ∈ U₀
          · simp [proj, hiU, haS i hiS]
          · simp [proj, hiU]
        · rintro ⟨haU, haS⟩
          refine ⟨a₀, haS, ?_⟩
          ext i
          by_cases hiU : i ∈ U₀
          · simp [proj, hiU]
          · simp [proj, hiU, haU i hiU]
      rw [← hfib, himg]
      refine Finset.sum_congr rfl fun a₀ ha₀ => ?_
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at ha₀
      have hfilt_eq : (Finset.univ.filter (fun a : Fin n → V => ∀ i ∈ S, a i = val i)).filter
          (fun a => proj a = a₀) =
          Finset.univ.filter (fun a : Fin n → V => ∀ i ∈ U₀, a i = a₀ i) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, hproj⟩ i hiU
          have h := congr_fun hproj i
          simpa [proj, hiU] using h
        · intro haU
          refine ⟨fun i hiS => ?_, ?_⟩
          · rw [haU i (hSU₀ hiS)]
            exact ha₀.2 i hiS
          · ext i
            by_cases hiU : i ∈ U₀
            · simp [proj, hiU, haU i hiU]
            · simp [proj, hiU, ha₀.1 i hiU]
      rw [hfilt_eq]
      exact dag_jointOfKer_anc_marginal G_k ker_k hloc_k U₀ hclosed_k a₀
    rw [hrew G' (dagDoKernel M.ker (dagDoAssign (X ∪ ZW) val)) (dag_doKernel_local M (X ∪ ZW) val) hU₀_G',
        hrew Gx (dagDoKernel M.ker (dagDoAssign X val)) (dag_doKernel_local M X val) hU₀_Gx]
    refine Finset.sum_congr rfl fun a₀ _ => Finset.prod_congr rfl fun i hiU₀ => ?_
    have hiZW : i ∉ ZW := Finset.disjoint_right.mp hDisj_ZW_anc hiU₀
    simp [dagDoKernel, dagDoAssign, hiZW]
  have hYW_sub : Y ∪ W ⊆ U₀ := dag_subset_anc Gx (Y ∪ W)
  have hW_sub : W ⊆ U₀ := Finset.subset_union_right.trans hYW_sub
  have hPxzw_YW := hStep1 (Y ∪ W) hYW_sub
  have hPxzw_W := hStep1 W hW_sub
  -- Step 2: P_{X ∪ Z} vs P_{X ∪ ZW} via `dag_moralSep_kernel_mod_factor`.
  have hsep' : dagMoralSep G' Y Z (X ∪ W) := dag_dSep_implies_moralSep G' Y Z (X ∪ W) hdsep
  have hDisj_Z_XW : Disjoint Z (X ∪ W) :=
    Finset.disjoint_union_right.mpr ⟨hXZ.symm, hWZ.symm⟩
  have hpa_sub : ∀ i, (dagMutilateIn M.dag (X ∪ Z)).pa i ⊆ G'.pa i := by
    intro i j hj
    dsimp only [G', dagMutilateIn] at hj ⊢
    split_ifs at hj with h1 h2
    · exact absurd hj (Finset.notMem_empty j)
    · have hZW_sub : X ∪ ZW ⊆ X ∪ Z :=
        Finset.union_subset_union_right X (Finset.filter_subset _ _)
      exact absurd (hZW_sub h2) h1
    · exact hj
  have hmod : ∀ i, i ∉ Z →
      dagDoKernel M.ker (dagDoAssign (X ∪ Z) val) i =
        dagDoKernel M.ker (dagDoAssign (X ∪ ZW) val) i := by
    intro i hiZ
    have hiZW : i ∉ ZW := fun h => hiZ (Finset.mem_filter.mp h).1
    funext a
    simp [dagDoKernel, dagDoAssign, hiZ, hiZW]
  have hStep2 := dag_moralSep_kernel_mod_factor G' (dagMutilateIn M.dag (X ∪ Z))
    (dagDoKernel M.ker (dagDoAssign (X ∪ ZW) val)) (dagDoKernel M.ker (dagDoAssign (X ∪ Z) val))
    (dag_doKernel_local M (X ∪ ZW) val) (dag_doKernel_local M (X ∪ Z) val)
    Y Z (X ∪ W) hDisj_Z_XW hsep' hpa_sub hmod val
  have hU_YW : Y ∪ (X ∪ W) = X ∪ (Y ∪ W) := by ext i; simp only [Finset.mem_union]; tauto
  have hU_XZ_YW : Y ∪ (X ∪ W) = (X ∪ Z) ∪ (Y ∪ W) ∨ True := Or.inr trivial
  have hR_xzw_YW : dagEventProb (dagDoDist M (X ∪ ZW) val) (Y ∪ (X ∪ W)) val =
      dagEventProb (dagDoDist M (X ∪ ZW) val) (Y ∪ W) val := by
    have heq : Y ∪ (X ∪ W) = (X ∪ ZW) ∪ (Y ∪ W) ∨ True := Or.inr trivial
    -- Wait: `(X ∪ W)` only contains `X`, NOT `ZW`! We want `dagEventProb (dagDoDist M (X ∪ ZW) val) (X ∪ S) = dagEventProb ... S`!
    -- Since `X ⊆ X ∪ ZW`, any `a` with `¬ (∀ i ∈ X, a i = val i)` has weight 0 in `dagDoDist M (X ∪ ZW) val`!
    have hsubX : ∀ S : Finset (Fin n),
        dagEventProb (dagDoDist M (X ∪ ZW) val) (X ∪ S) val =
          dagEventProb (dagDoDist M (X ∪ ZW) val) S val := by
      intro S
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases haX : ∀ i ∈ X, a i = val i
      · have hiff : (∀ i ∈ X ∪ S, a i = val i) ↔ (∀ i ∈ S, a i = val i) := by
          simp [Finset.mem_union, haX]
        simp [hiff]
      · rw [if_neg (fun h => haX fun i hi => h i (Finset.mem_union_left S hi))]
        split_ifs with hS
        · obtain ⟨i₀, hi₀X, hi₀ne⟩ := not_forall.mp haX
          obtain ⟨hi₀m, hne⟩ := not_imp.mp hi₀ne
          have hw0 : (dagDoDist M (X ∪ ZW) val).w a = 0 := by
            dsimp only [dagDoDist, dagJointOfKer]
            refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
            simp [dagDoKernel, dagDoAssign, hi₀m, diracDist, FiniteProb.diracDist, hne]
          exact hw0.symm
        · rfl
    rw [hU_YW, hsubX]
  have hR_xzw_W : dagEventProb (dagDoDist M (X ∪ ZW) val) (X ∪ W) val =
      dagEventProb (dagDoDist M (X ∪ ZW) val) W val := by
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases haX : ∀ i ∈ X, a i = val i
    · have hiff : (∀ i ∈ X ∪ W, a i = val i) ↔ (∀ i ∈ W, a i = val i) := by
        simp [Finset.mem_union, haX]
      simp [hiff]
    · rw [if_neg (fun h => haX fun i hi => h i (Finset.mem_union_left W hi))]
      split_ifs with hS
      · obtain ⟨i₀, hi₀X, hi₀ne⟩ := not_forall.mp haX
        obtain ⟨hi₀m, hne⟩ := not_imp.mp hi₀ne
        have hw0 : (dagDoDist M (X ∪ ZW) val).w a = 0 := by
          dsimp only [dagDoDist, dagJointOfKer]
          refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          simp [dagDoKernel, dagDoAssign, hi₀m, diracDist, FiniteProb.diracDist, hne]
        exact hw0.symm
      · rfl
  have hR_xz_sub : ∀ S : Finset (Fin n),
      dagEventProb (dagDoDist M (X ∪ Z) val) (X ∪ S) val =
        dagEventProb (dagDoDist M (X ∪ Z) val) S val := by
    intro S
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases haX : ∀ i ∈ X, a i = val i
    · have hiff : (∀ i ∈ X ∪ S, a i = val i) ↔ (∀ i ∈ S, a i = val i) := by
        simp [Finset.mem_union, haX]
      simp [hiff]
    · rw [if_neg (fun h => haX fun i hi => h i (Finset.mem_union_left S hi))]
      split_ifs with hS
      · obtain ⟨i₀, hi₀X, hi₀ne⟩ := not_forall.mp haX
        obtain ⟨hi₀m, hne⟩ := not_imp.mp hi₀ne
        have hw0 : (dagDoDist M (X ∪ Z) val).w a = 0 := by
          dsimp only [dagDoDist, dagJointOfKer]
          refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          simp [dagDoKernel, dagDoAssign, hi₀m, diracDist, FiniteProb.diracDist, hne]
        exact hw0.symm
      · rfl
  change dagEventProb (dagDoDist M (X ∪ Z) val) (Y ∪ (X ∪ W)) val *
      dagEventProb (dagDoDist M (X ∪ ZW) val) (X ∪ W) val =
    dagEventProb (dagDoDist M (X ∪ ZW) val) (Y ∪ (X ∪ W)) val *
      dagEventProb (dagDoDist M (X ∪ Z) val) (X ∪ W) val at hStep2
  rw [hU_YW, hR_xz_sub, hR_xz_sub, ← hU_YW, hR_xzw_YW, hR_xzw_W, hPxzw_YW, hPxzw_W] at hStep2
  exact hStep2

/-- **Pearl Do-Calculus Rule 3 (Insertion/Deletion of Actions):**
If `(Y ⊥ Z | X, W)_{G_{\overline{X}, \overline{Z(W)}}}` and `P_{do(x, z)}(W) > 0`, `P_{do(x)}(W) > 0`,
then `P_{do(x, z)}(Y | W) = P_{do(x)}(Y | W)`. -/
theorem doCalc_rule3_sound {n : ℕ} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (M : FinDAGSCM n V) (X Y Z W : Finset (Fin n))
    (hXY : Disjoint X Y) (hXZ : Disjoint X Z)
    (hYW : Disjoint Y W) (hWZ : Disjoint W Z)
    (hdsep : dagDSep (dagMutilateIn M.dag (X ∪ Z.filter (fun z => z ∉ dagAnc (dagMutilateIn M.dag X) W)))
      Y Z (X ∪ W))
    (val : Fin n → V)
    (hpos_xz : 0 < dagEventProb (dagDoDist M (X ∪ Z) val) W val)
    (hpos_x : 0 < dagEventProb (dagDoDist M X val) W val) :
    dagCondProb (dagDoDist M (X ∪ Z) val) Y W val =
      dagCondProb (dagDoDist M X val) Y W val := by
  have hfac := doCalc_rule3_factor M X Y Z W hXY hXZ hYW hWZ hdsep val
  dsimp only [dagCondProb]
  exact (div_eq_div_iff hpos_xz.ne' hpos_x.ne').mpr hfac

/-! ## Part 4: 4-Variable Frontdoor Identification & Direct-Effect Failure Wall -/

/-- Canonical 4-variable Frontdoor DAG over `(0 = U, 1 = X, 2 = M, 3 = Y)`:
`U → X`, `U → Y`, `X → M`, `M → Y` (no `U → M` edge and no direct `X → Y` edge). -/
def frontdoorDAG : TopoDAG 4 where
  pa
    | ⟨0, _⟩ => ∅
    | ⟨1, _⟩ => {0}
    | ⟨2, _⟩ => {1}
    | ⟨3, _⟩ => {0, 2}
  topo i j hj := by
    fin_cases i <;> simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty] at hj
    · exact False.elim hj
    · subst hj; decide
    · subst hj; decide
    · rcases hj with rfl | rfl <;> decide

/-- Canonical node assignment builder for 4-variable `(U, X, M, Y)` models. -/
def frontdoorVal {V : Type} (u x m y : V) : Fin 4 → V
  | ⟨0, _⟩ => u
  | ⟨1, _⟩ => x
  | ⟨2, _⟩ => m
  | ⟨3, _⟩ => y

/-- Full `(X, M)` overlap premise on a 4-variable model: every `(x, m)` pair has strictly
positive observational joint probability `P(X = x, M = m) > 0`. -/
def frontdoorOverlap {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (M : FinDAGSCM 4 V) : Prop :=
  ∀ x m : V, 0 < dagEventProb (dagObsDist M) {1, 2} (frontdoorVal x x m x)

/-- Pearl's frontdoor adjustment formula for `P(Y = y | do(X := x₀))` expressed solely in
terms of the observational distribution `P := dagObsDist M`. -/
noncomputable def frontdoorFormula {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (M : FinDAGSCM 4 V) (x₀ y : V) : ℝ :=
  ∑ m : V,
    dagCondProb (dagObsDist M) {2} {1} (frontdoorVal x₀ x₀ m y) *
      ∑ x' : V,
        dagCondProb (dagObsDist M) {3} {1, 2} (frontdoorVal x' x' m y) *
          dagEventProb (dagObsDist M) {1} (frontdoorVal x' x' m y)

theorem frontdoor_obs_eq_doEmpty {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (M : FinDAGSCM 4 V) (val : Fin 4 → V) :
    dagObsDist M = dagDoDist M ∅ val := by
  dsimp only [dagObsDist, dagDoDist]
  have hG : dagMutilateIn M.dag ∅ = M.dag := by
    cases M with
    | mk dag ker loc =>
      simp only [dagMutilateIn, Finset.notMem_empty, ↓reduceIte]
  have hker : dagDoKernel M.ker (dagDoAssign ∅ val) = M.ker := by
    funext i a
    simp [dagDoKernel, dagDoAssign]
  congr 1 <;> simp [hG, hker]

theorem frontdoor_eventProb_empty {V : Type} [Fintype V] [DecidableEq V]
    (P : FinDist (Fin 4 → V)) (val : Fin 4 → V) :
    dagEventProb P ∅ val = 1 := by
  dsimp only [dagEventProb]
  simp [P.sum_eq_one]

theorem frontdoor_eventProb_eq_of_eq_on {V : Type} [Fintype V] [DecidableEq V]
    (P : FinDist (Fin 4 → V)) (S : Finset (Fin 4)) {v₁ v₂ : Fin 4 → V}
    (heq : ∀ i ∈ S, v₁ i = v₂ i) :
    dagEventProb P S v₁ = dagEventProb P S v₂ := by
  refine Finset.sum_congr rfl fun a _ => ?_
  have hiff : (∀ i ∈ S, a i = v₁ i) ↔ (∀ i ∈ S, a i = v₂ i) := by
    constructor <;> intro h i hi
    · rw [h i hi, heq i hi]
    · rw [h i hi, ← heq i hi]
  simp [hiff]

theorem frontdoor_condProb_eq_of_eq_on {V : Type} [Fintype V] [DecidableEq V]
    (P : FinDist (Fin 4 → V)) (Y C : Finset (Fin 4)) {v₁ v₂ : Fin 4 → V}
    (heq : ∀ i ∈ Y ∪ C, v₁ i = v₂ i) :
    dagCondProb P Y C v₁ = dagCondProb P Y C v₂ := by
  dsimp only [dagCondProb]
  rw [frontdoor_eventProb_eq_of_eq_on P (Y ∪ C) heq,
    frontdoor_eventProb_eq_of_eq_on P C (fun i hi => heq i (Finset.mem_union_right Y hi))]

theorem frontdoor_eventProb_total_partition {V : Type} [Fintype V] [DecidableEq V]
    (P : FinDist (Fin 4 → V)) (S : Finset (Fin 4)) (idx : Fin 4)
    (v : V → Fin 4 → V)
    (hv_const : ∀ x y i, i ∈ S → v x i = v y i) (hv_idx : ∀ x, v x idx = x) (x₀ : V) :
    dagEventProb P S (v x₀) = ∑ x : V, dagEventProb P (insert idx S) (v x) := by
  dsimp only [dagEventProb]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases haS : ∀ i ∈ S, a i = v x₀ i
  · have haS_all : ∀ x, ∀ i ∈ S, a i = v x i := fun x i hi => (haS i hi).trans (hv_const x₀ x i hi)
    rw [if_pos haS]
    have hsum : (∑ x : V, if (∀ i ∈ insert idx S, a i = v x i) then P.w a else 0) =
        ∑ x : V, if a idx = x then P.w a else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have hiff : (∀ i ∈ insert idx S, a i = v x i) ↔ a idx = x := by
        simp [Finset.mem_insert, haS_all x, hv_idx x]
      simp [hiff]
    rw [hsum]
    simp
  · rw [if_neg haS]
    refine (Finset.sum_eq_zero fun x _ => ?_).symm
    have hnot : ¬ ∀ i ∈ insert idx S, a i = v x i := by
      intro h
      exact haS fun i hi => (h i (Finset.mem_insert_of_mem hi)).trans (hv_const x x₀ i hi)
    rw [if_neg hnot]

/-- **4-Variable Frontdoor Identification Theorem (`frontdoor_identifies_doDist`):**
In any 4-variable SCM over `frontdoorDAG` (`U → X`, `U → Y`, `X → M`, `M → Y`) satisfying
`frontdoorOverlap M`, the interventional distribution `P(Y = y | do(X := x₀))` is uniquely
identified from observational probabilities via Pearl's frontdoor adjustment formula. -/
theorem frontdoor_identifies_doDist {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (M : FinDAGSCM 4 V) (hDAG : M.dag = frontdoorDAG)
    (hov : frontdoorOverlap M) (x₀ y : V) :
    dagEventProb (dagDoDist M {1} (frontdoorVal x₀ x₀ x₀ y)) {3} (frontdoorVal x₀ x₀ x₀ y) =
      frontdoorFormula M x₀ y := by
  have hdsep_M_X_out : dagDSep (dagMutilateOut M.dag {1}) {1} {2} ∅ := by
    rw [hDAG]
    have hinv : ∀ d v, ActiveState (dagMutilateOut frontdoorDAG {1}) {1} ∅ d v →
        (v = 0 ∨ v = 1) ∨ (v = 3 ∧ d = true) := by
      intro d v hact
      induction hact with
      | base ha _ =>
        simp only [Finset.mem_singleton] at ha
        exact Or.inl (Or.inr ha)
      | fwd_from_out _ hvw _ ih =>
        rcases ih with (rfl | rfl) | ⟨rfl, hfalse⟩
        · fin_cases w <;> simp [dagMutilateOut, frontdoorDAG] at hvw
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr ⟨rfl, rfl⟩
        · fin_cases w <;> simp [dagMutilateOut, frontdoorDAG] at hvw
        · contradiction
      | fwd_from_in _ hvw _ ih =>
        rcases ih with (rfl | rfl) | ⟨rfl, _⟩
        · fin_cases w <;> simp [dagMutilateOut, frontdoorDAG] at hvw
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr ⟨rfl, rfl⟩
        · fin_cases w <;> simp [dagMutilateOut, frontdoorDAG] at hvw
        · fin_cases w <;> simp [dagMutilateOut, frontdoorDAG] at hvw
      | bwd_from_out _ hwv _ ih =>
        rcases ih with (rfl | rfl) | ⟨_, hfalse⟩
        · fin_cases w <;> simp [dagMutilateOut, frontdoorDAG] at hwv
        · fin_cases w <;> simp [dagMutilateOut, frontdoorDAG] at hwv
          exact Or.inl (Or.inl rfl)
        · contradiction
      | collider_jump _ _ _ hc _ =>
        have hanc0 : dagAnc (dagMutilateOut frontdoorDAG {1}) ∅ = ∅ := by
          refine Finset.Subset.antisymm
            (dag_anc_min _ Finset.Subset.rfl (fun _ h => absurd h (Finset.notMem_empty _)))
            (Finset.empty_subset _)
        rw [hanc0] at hc
        exact absurd hc (Finset.notMem_empty _)
    intro b hb d hact
    simp only [Finset.mem_singleton] at hb
    subst hb
    rcases hinv d 2 hact with (h0 | h1) | ⟨h3, _⟩
    · exact absurd h0 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h3 (by decide)
  have hdsep_Y_M_out : ∀ Xset : Finset (Fin 4),
      dagDSep (dagMutilateOut (dagMutilateIn M.dag Xset) {2}) {3} {2} {1} := by
    intro Xset b hb d hact
    simp only [Finset.mem_singleton] at hb
    subst hb
    have hnot2 : ∀ d v, ActiveState (dagMutilateOut (dagMutilateIn M.dag Xset) {2}) {3} {1} d v →
        v ≠ 2 := by
      intro d v hact'
      cases hact' with
      | base ha _ =>
        simp only [Finset.mem_singleton] at ha
        subst ha; decide
      | fwd_from_out hprev hvw _ =>
        intro heq; subst heq
        dsimp only [dagMutilateOut, dagMutilateIn] at hvw
        rw [hDAG] at hvw
        have hv1 : v = 1 := by
          split_ifs at hvw
          · exact absurd (Finset.mem_sdiff.mp hvw).1 (Finset.notMem_empty _)
          · have hvpa : v ∈ frontdoorDAG.pa 2 := (Finset.mem_sdiff.mp hvw).1
            simpa [frontdoorDAG] using hvpa
        exact dag_activeState_not_mem_C hprev (hv1 ▸ Finset.mem_singleton_self 1)
      | fwd_from_in hprev hvw _ =>
        intro heq; subst heq
        dsimp only [dagMutilateOut, dagMutilateIn] at hvw
        rw [hDAG] at hvw
        have hv1 : v = 1 := by
          split_ifs at hvw
          · exact absurd (Finset.mem_sdiff.mp hvw).1 (Finset.notMem_empty _)
          · have hvpa : v ∈ frontdoorDAG.pa 2 := (Finset.mem_sdiff.mp hvw).1
            simpa [frontdoorDAG] using hvpa
        exact dag_activeState_not_mem_C hprev (hv1 ▸ Finset.mem_singleton_self 1)
      | bwd_from_out _ hwv _ =>
        intro heq; subst heq
        dsimp only [dagMutilateOut] at hwv
        exact (Finset.mem_sdiff.mp hwv).2 (Finset.mem_singleton_self 2)
      | collider_jump _ _ hwc _ _ =>
        intro heq; subst heq
        dsimp only [dagMutilateOut] at hwc
        exact (Finset.mem_sdiff.mp hwc).2 (Finset.mem_singleton_self 2)
    exact hnot2 d 2 hact rfl
  have hdsep_Y_X_mutil : dagDSep (dagMutilateIn M.dag {1, 2}) {3} {1} {2} := by
    intro b hb d hact
    simp only [Finset.mem_singleton] at hb
    subst hb
    have hnot1 : ∀ d v, ActiveState (dagMutilateIn M.dag {1, 2}) {3} {2} d v → v ≠ 1 := by
      intro d v hact'
      cases hact' with
      | base ha _ =>
        simp only [Finset.mem_singleton] at ha
        subst ha; decide
      | fwd_from_out _ hvw _ =>
        intro heq; subst heq
        dsimp only [dagMutilateIn] at hvw
        simp at hvw
      | fwd_from_in _ hvw _ =>
        intro heq; subst heq
        dsimp only [dagMutilateIn] at hvw
        simp at hvw
      | bwd_from_out _ hwv _ =>
        intro heq; subst heq
        dsimp only [dagMutilateIn] at hwv
        rw [hDAG] at hwv
        fin_cases v <;> simp [frontdoorDAG] at hwv
      | collider_jump _ _ hwc _ _ =>
        intro heq; subst heq
        dsimp only [dagMutilateIn] at hwc
        rw [hDAG] at hwc
        fin_cases c <;> simp [frontdoorDAG] at hwc
    exact hnot1 d 1 hact rfl
  have hdsep_X_M_mutil : dagDSep (dagMutilateIn M.dag {2}) {1} {2} ∅ := by
    rw [hDAG]
    have hinv : ∀ d v, ActiveState (dagMutilateIn frontdoorDAG {2}) {1} ∅ d v →
        (v = 0 ∨ v = 1) ∨ (v = 3 ∧ d = true) := by
      intro d v hact
      induction hact with
      | base ha _ =>
        simp only [Finset.mem_singleton] at ha
        exact Or.inl (Or.inr ha)
      | fwd_from_out _ hvw _ ih =>
        rcases ih with (rfl | rfl) | ⟨rfl, hfalse⟩
        · fin_cases w <;> simp [dagMutilateIn, frontdoorDAG] at hvw
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr ⟨rfl, rfl⟩
        · fin_cases w <;> simp [dagMutilateIn, frontdoorDAG] at hvw
        · contradiction
      | fwd_from_in _ hvw _ ih =>
        rcases ih with (rfl | rfl) | ⟨rfl, _⟩
        · fin_cases w <;> simp [dagMutilateIn, frontdoorDAG] at hvw
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr ⟨rfl, rfl⟩
        · fin_cases w <;> simp [dagMutilateIn, frontdoorDAG] at hvw
        · fin_cases w <;> simp [dagMutilateIn, frontdoorDAG] at hvw
      | bwd_from_out _ hwv _ ih =>
        rcases ih with (rfl | rfl) | ⟨_, hfalse⟩
        · fin_cases w <;> simp [dagMutilateIn, frontdoorDAG] at hwv
        · fin_cases w <;> simp [dagMutilateIn, frontdoorDAG] at hwv
          exact Or.inl (Or.inl rfl)
        · contradiction
      | collider_jump _ _ _ hc _ =>
        have hanc0 : dagAnc (dagMutilateIn frontdoorDAG {2}) ∅ = ∅ := by
          refine Finset.Subset.antisymm
            (dag_anc_min _ Finset.Subset.rfl (fun _ h => absurd h (Finset.notMem_empty _)))
            (Finset.empty_subset _)
        rw [hanc0] at hc
        exact absurd hc (Finset.notMem_empty _)
    intro b hb d hact
    simp only [Finset.mem_singleton] at hb
    subst hb
    rcases hinv d 2 hact with (h0 | h1) | ⟨h3, _⟩
    · exact absurd h0 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h3 (by decide)
  -- 2. Establish strict positivity of all conditioned events from `hov`.
  have hpos_XM : ∀ x m : V, ∀ val : Fin 4 → V, val 1 = x → val 2 = m →
      0 < dagEventProb (dagObsDist M) {1, 2} val := by
    intro x m val hx hm
    have heq := frontdoor_eventProb_eq_of_eq_on (dagObsDist M) {1, 2}
      (v₁ := val) (v₂ := frontdoorVal x x m x) (fun i hi => by
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact hx
        · have hi2 : i = 2 := Finset.mem_singleton.mp hi'
          subst hi2; exact hm)
    rw [heq]
    exact hov x m
  have hpos_X : ∀ x : V, ∀ val : Fin 4 → V, val 1 = x →
      0 < dagEventProb (dagObsDist M) {1} val := by
    intro x val hx
    have h12 := hpos_XM x x val hx rfl
    exact lt_of_lt_of_le h12 (dag_eventProb_mono _ (by intro i hi; simp_all) val)
  have hpos_doX_M : ∀ x m : V, ∀ val : Fin 4 → V, val 1 = x → val 2 = m →
      0 < dagEventProb (dagDoDist M {1} val) {2} val := by
    intro x m val hx hm
    have hdsep1 : dagDSep (dagMutilateOut (dagMutilateIn M.dag ∅) {1}) {2} {1} (∅ ∪ ∅) := by
      simpa [dagMutilateIn] using hdsep_M_X_out
    have hr2 := doCalc_rule2_factor M ∅ {2} {1} ∅ (Finset.disjoint_empty_left _)
      (by decide) (Finset.disjoint_empty_left _) hdsep1 val
    simp only [Finset.empty_union, Finset.union_empty] at hr2
    rw [← frontdoor_obs_eq_doEmpty M val, frontdoor_eventProb_empty] at hr2
    have h12 : dagEventProb (dagObsDist M) ({2} ∪ {1}) val =
        dagEventProb (dagObsDist M) {1, 2} val := by
      congr 1; ext i; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [h12] at hr2
    have hnum : 0 < dagEventProb (dagObsDist M) {1, 2} val := hpos_XM x m val hx hm
    have hden : 0 < dagEventProb (dagObsDist M) {1} val := hpos_X x val hx
    nlinarith
  have hpos_doM_X : ∀ m x' : V, ∀ val : Fin 4 → V, val 1 = x' → val 2 = m →
      0 < dagEventProb (dagDoDist M {2} val) {1} val := by
    intro m x' val hx' hm
    have hZW : ({2} : Finset (Fin 4)).filter (fun z => z ∉ dagAnc (dagMutilateIn M.dag ∅) ∅) = {2} := by
      have hanc0 : dagAnc (dagMutilateIn M.dag ∅) ∅ = ∅ :=
        Finset.Subset.antisymm
          (dag_anc_min _ Finset.Subset.rfl (fun _ h => absurd h (Finset.notMem_empty _)))
          (Finset.empty_subset _)
      simp [hanc0]
    have hdsep3 : dagDSep (dagMutilateIn M.dag (∅ ∪ ({2} : Finset (Fin 4)).filter
        (fun z => z ∉ dagAnc (dagMutilateIn M.dag ∅) ∅))) {1} {2} (∅ ∪ ∅) := by
      rw [Finset.empty_union, hZW]
      exact hdsep_X_M_mutil
    have hr3 := doCalc_rule3_factor M ∅ {1} {2} ∅ (Finset.disjoint_empty_left _)
      (Finset.disjoint_empty_left _) (Finset.disjoint_empty_right _)
      (Finset.disjoint_empty_left _) hdsep3 val
    simp only [Finset.empty_union] at hr3
    rw [← frontdoor_obs_eq_doEmpty M val, frontdoor_eventProb_empty,
      frontdoor_eventProb_empty, mul_one, mul_one] at hr3
    rw [hr3]
    exact hpos_X x' val hx'
  -- 3. Combine Pearl's Rule 2 and Rule 3 steps for each `m` and `x'`.
  let val₀ := frontdoorVal x₀ x₀ x₀ y
  have hpartM : dagEventProb (dagDoDist M {1} val₀) {3} val₀ =
      ∑ m : V, dagEventProb (dagDoDist M {1} val₀) {2, 3} (frontdoorVal x₀ x₀ m y) := by
    have h := frontdoor_eventProb_total_partition (dagDoDist M {1} val₀) {3} 2
      (fun m => frontdoorVal x₀ x₀ m y)
      (fun a b i hi => by have hi3 : i = 3 := Finset.mem_singleton.mp hi; subst hi3; rfl)
      (fun m => rfl) x₀
    simpa [show insert (2 : Fin 4) {3} = {2, 3} from rfl] using h
  rw [hpartM]
  dsimp only [frontdoorFormula]
  refine Finset.sum_congr rfl fun m _ => ?_
  let valM := frontdoorVal x₀ x₀ m y
  have hdoX_eq : dagDoDist M {1} val₀ = dagDoDist M {1} valM := by
    dsimp only [dagDoDist]
    have hassign : dagDoAssign {1} val₀ = dagDoAssign {1} valM := by
      funext i
      by_cases hi : i = 1
      · subst hi; simp [dagDoAssign, val₀, valM, frontdoorVal]
      · simp [dagDoAssign, hi]
    simp [hassign]
  rw [hdoX_eq]
  have hm_pos : 0 < dagEventProb (dagDoDist M {1} valM) {2} valM :=
    hpos_doX_M x₀ m valM rfl rfl
  have hprod_m : dagEventProb (dagDoDist M {1} valM) {2, 3} valM =
      dagEventProb (dagDoDist M {1} valM) {2} valM *
        dagCondProb (dagDoDist M {1} valM) {3} {2} valM := by
    dsimp only [dagCondProb]
    have h23 : ({3} ∪ {2} : Finset (Fin 4)) = {2, 3} := by
      ext i; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [h23, mul_div_cancel₀ _ hm_pos.ne']
  rw [hprod_m]
  -- Step 2: `P_{do(x₀)}(M = m) = P(M = m | X = x₀)`.
  have hstep2 : dagEventProb (dagDoDist M {1} valM) {2} valM =
      dagCondProb (dagObsDist M) {2} {1} valM := by
    have hdsep1 : dagDSep (dagMutilateOut (dagMutilateIn M.dag ∅) {1}) {2} {1} (∅ ∪ ∅) := by
      simpa [dagMutilateIn] using hdsep_M_X_out
    have hr2 := doCalc_rule2_sound M ∅ {2} {1} ∅ (Finset.disjoint_empty_left _)
      (by decide) (Finset.disjoint_empty_left _) hdsep1 valM
      (by simpa [← frontdoor_obs_eq_doEmpty M valM] using hpos_X x₀ valM rfl)
      (by rw [frontdoor_eventProb_empty]; norm_num)
    simp only [Finset.empty_union, Finset.union_empty] at hr2
    rw [← frontdoor_obs_eq_doEmpty M valM] at hr2
    have hcond_eq : dagCondProb (dagDoDist M {1} valM) {2} ∅ valM =
        dagEventProb (dagDoDist M {1} valM) {2} valM := by
      simp [dagCondProb, frontdoor_eventProb_empty]
    rw [← hcond_eq, ← hr2]
  -- Step 3: `P_{do(x₀)}(Y = y | M = m) = P_{do(x₀, m)}(Y = y)`.
  have hstep3 : dagCondProb (dagDoDist M {1} valM) {3} {2} valM =
      dagEventProb (dagDoDist M {1, 2} valM) {3} valM := by
    have hdsep2 : dagDSep (dagMutilateOut (dagMutilateIn M.dag {1}) {2}) {3} {2} ({1} ∪ ∅) := by
      simpa [Finset.union_empty] using hdsep_Y_M_out {1}
    have hr2 := doCalc_rule2_sound M {1} {3} {2} ∅ (by decide) (by decide)
      (Finset.disjoint_empty_left _) hdsep2 valM
      (by simpa [Finset.union_empty] using hm_pos)
      (by rw [frontdoor_eventProb_empty]; norm_num)
    simp only [Finset.union_empty] at hr2
    have h12 : ({1} ∪ {2} : Finset (Fin 4)) = {1, 2} := rfl
    rw [h12] at hr2
    simpa [dagCondProb, frontdoor_eventProb_empty] using hr2
  -- Step 4: `P_{do(x₀, m)}(Y = y) = P_{do(m)}(Y = y)`.
  have hstep4 : dagEventProb (dagDoDist M {1, 2} valM) {3} valM =
      dagEventProb (dagDoDist M {2} valM) {3} valM := by
    have hZW1 : ({1} : Finset (Fin 4)).filter (fun z => z ∉ dagAnc (dagMutilateIn M.dag {2}) ∅) = {1} := by
      have hanc0 : dagAnc (dagMutilateIn M.dag {2}) ∅ = ∅ :=
        Finset.Subset.antisymm
          (dag_anc_min _ Finset.Subset.rfl (fun _ h => absurd h (Finset.notMem_empty _)))
          (Finset.empty_subset _)
      simp [hanc0]
    have h21 : ({2} ∪ {1} : Finset (Fin 4)) = {1, 2} := by
      ext i; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    have hdsep3 : dagDSep (dagMutilateIn M.dag ({2} ∪ ({1} : Finset (Fin 4)).filter
        (fun z => z ∉ dagAnc (dagMutilateIn M.dag {2}) ∅))) {3} {1} ({2} ∪ ∅) := by
      rw [hZW1, h21, Finset.union_empty]
      exact hdsep_Y_X_mutil
    have hr3 := doCalc_rule3_sound M {2} {3} {1} ∅ (by decide) (by decide)
      (Finset.disjoint_empty_right _) (Finset.disjoint_empty_left _) hdsep3 valM
      (by rw [frontdoor_eventProb_empty]; norm_num)
      (by rw [frontdoor_eventProb_empty]; norm_num)
    rw [h21] at hr3
    simpa [dagCondProb, frontdoor_eventProb_empty] using hr3
  -- Step 5: partition `P_{do(m)}(Y = y)` over `x'`.
  have hpartX : dagEventProb (dagDoDist M {2} valM) {3} valM =
      ∑ x' : V, dagEventProb (dagDoDist M {2} valM) {1, 3} (frontdoorVal x' x' m y) := by
    have h := frontdoor_eventProb_total_partition (dagDoDist M {2} valM) {3} 1
      (fun x' => frontdoorVal x' x' m y)
      (fun a b i hi => by have hi3 : i = 3 := Finset.mem_singleton.mp hi; subst hi3; rfl)
      (fun x' => rfl) x₀
    rw [frontdoor_eventProb_eq_of_eq_on (dagDoDist M {2} valM) {3}
      (v₁ := valM) (v₂ := frontdoorVal x₀ x₀ m y) (fun i hi => by
        have hi3 : i = 3 := Finset.mem_singleton.mp hi; subst hi3; rfl)]
    simpa [show insert (1 : Fin 4) {3} = {1, 3} from rfl] using h
  rw [hstep2, hstep3, hstep4, hpartX]
  congr 1
  refine Finset.sum_congr rfl fun x' _ => ?_
  let valXM := frontdoorVal x' x' m y
  have hdoM_eq : dagDoDist M {2} valM = dagDoDist M {2} valXM := by
    dsimp only [dagDoDist]
    have hassign : dagDoAssign {2} valM = dagDoAssign {2} valXM := by
      funext i
      by_cases hi : i = 2
      · subst hi; simp [dagDoAssign, valM, valXM, frontdoorVal]
      · simp [dagDoAssign, hi]
    simp [hassign]
  rw [hdoM_eq]
  have hx'_pos : 0 < dagEventProb (dagDoDist M {2} valXM) {1} valXM :=
    hpos_doM_X m x' valXM rfl rfl
  have hprod_x : dagEventProb (dagDoDist M {2} valXM) {1, 3} valXM =
      dagCondProb (dagDoDist M {2} valXM) {3} {1} valXM *
        dagEventProb (dagDoDist M {2} valXM) {1} valXM := by
    dsimp only [dagCondProb]
    have h13 : ({3} ∪ {1} : Finset (Fin 4)) = {1, 3} := by
      ext i; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [h13, div_mul_cancel₀ _ hx'_pos.ne']
  rw [hprod_x]
  -- Step 6: `P_{do(m)}(X = x') = P(X = x')`.
  have hstep6 : dagEventProb (dagDoDist M {2} valXM) {1} valXM =
      dagEventProb (dagObsDist M) {1} valXM := by
    have hZW2 : ({2} : Finset (Fin 4)).filter (fun z => z ∉ dagAnc (dagMutilateIn M.dag ∅) ∅) = {2} := by
      have hanc0 : dagAnc (dagMutilateIn M.dag ∅) ∅ = ∅ :=
        Finset.Subset.antisymm
          (dag_anc_min _ Finset.Subset.rfl (fun _ h => absurd h (Finset.notMem_empty _)))
          (Finset.empty_subset _)
      simp [hanc0]
    have hdsep3 : dagDSep (dagMutilateIn M.dag (∅ ∪ ({2} : Finset (Fin 4)).filter
        (fun z => z ∉ dagAnc (dagMutilateIn M.dag ∅) ∅))) {1} {2} (∅ ∪ ∅) := by
      rw [Finset.empty_union, hZW2]
      exact hdsep_X_M_mutil
    have hr3 := doCalc_rule3_sound M ∅ {1} {2} ∅ (Finset.disjoint_empty_left _)
      (Finset.disjoint_empty_left _) (Finset.disjoint_empty_right _)
      (Finset.disjoint_empty_left _) hdsep3 valXM
      (by simpa [Finset.empty_union] using hx'_pos)
      (by rw [← frontdoor_obs_eq_doEmpty M valXM]; exact hpos_X x' valXM rfl)
    simp only [Finset.empty_union] at hr3
    rw [← frontdoor_obs_eq_doEmpty M valXM] at hr3
    simpa [dagCondProb, frontdoor_eventProb_empty] using hr3
  -- Step 7: `P_{do(m)}(Y = y | X = x') = P(Y = y | X = x', M = m)`.
  have hstep7 : dagCondProb (dagDoDist M {2} valXM) {3} {1} valXM =
      dagCondProb (dagObsDist M) {3} {1, 2} valXM := by
    have hdsep2 : dagDSep (dagMutilateOut (dagMutilateIn M.dag ∅) {2}) {3} {2} (∅ ∪ {1}) := by
      simpa [dagMutilateIn, Finset.empty_union] using hdsep_Y_M_out ∅
    have hr2 := doCalc_rule2_sound M ∅ {3} {2} {1} (Finset.disjoint_empty_left _)
      (by decide) (by decide) hdsep2 valXM
      (by
        rw [← frontdoor_obs_eq_doEmpty M valXM]
        have h21 : ({2} ∪ {1} : Finset (Fin 4)) = {1, 2} := by
          ext i; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
        rw [h21]
        exact hpos_XM x' m valXM rfl rfl)
      (by simpa [Finset.empty_union] using hx'_pos)
    simp only [Finset.empty_union] at hr2
    rw [← frontdoor_obs_eq_doEmpty M valXM] at hr2
    have h21 : ({2} ∪ {1} : Finset (Fin 4)) = {1, 2} := by
      ext i; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [h21] at hr2
    exact hr2.symm
  rw [hstep6, hstep7]

/-- Direct-effect DAG over `(U, X, M, Y)` adding the direct edge `X → Y` (`pa 3 = {0, 1, 2}`). -/
def frontdoorDirectWitnessDAG : TopoDAG 4 where
  pa
    | ⟨0, _⟩ => ∅
    | ⟨1, _⟩ => {0}
    | ⟨2, _⟩ => {1}
    | ⟨3, _⟩ => {0, 1, 2}
  topo i j hj := by
    fin_cases i <;> simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty] at hj
    · exact False.elim hj
    · subst hj; decide
    · subst hj; decide
    · rcases hj with rfl | rfl | rfl <;> decide

/-- Helper Bernoulli `FinDist Bool` for the direct-effect witness. -/
noncomputable def dagBernBool (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : FinDist Bool where
  w b := if b then p else 1 - p
  nonneg b := by cases b <;> simp <;> linarith
  sum_eq_one := by simp

/-- Concrete 4-variable SCM with direct `X → Y` effect (`Y | X=true ~ Bern(3/4)`,
`Y | X=false ~ Bern(1/4)`), confounder `U ~ Bern(1/2)`, `X | U ~ Bern(3/4)` if `U` else `Bern(1/4)`,
and mediator `M ~ Bern(1/2)` independent of `X`. -/
noncomputable def frontdoorDirectWitnessSCM : FinDAGSCM 4 Bool where
  dag := frontdoorDirectWitnessDAG
  ker
    | ⟨0, _⟩, _ => dagBernBool (1 / 2) (by norm_num) (by norm_num)
    | ⟨1, _⟩, a => if a 0 then dagBernBool (3 / 4) (by norm_num) (by norm_num)
                   else dagBernBool (1 / 4) (by norm_num) (by norm_num)
    | ⟨2, _⟩, _ => dagBernBool (1 / 2) (by norm_num) (by norm_num)
    | ⟨3, _⟩, a => if a 1 then dagBernBool (3 / 4) (by norm_num) (by norm_num)
                   else dagBernBool (1 / 4) (by norm_num) (by norm_num)
  local_pa i a b hab := by
    fin_cases i
    · rfl
    · have h0 : a 0 = b 0 := hab 0 (by simp [frontdoorDirectWitnessDAG])
      simp [h0]
    · rfl
    · have h1 : a 1 = b 1 := hab 1 (by simp [frontdoorDirectWitnessDAG])
      simp [h1]

/-- Expand a sum over `Fin 4 → Bool` into four nested boolean sums. -/
theorem frontdoor_bool_sum (f : (Fin 4 → Bool) → ℝ) :
    (∑ a : Fin 4 → Bool, f a) =
      ∑ u : Bool, ∑ x : Bool, ∑ m : Bool, ∑ y : Bool, f (frontdoorVal u x m y) := by
  let e : Bool × Bool × Bool × Bool ≃ (Fin 4 → Bool) :=
    { toFun := fun p => frontdoorVal p.1 p.2.1 p.2.2.1 p.2.2.2
      invFun := fun a => (a 0, a 1, a 2, a 3)
      left_inv := fun ⟨u, x, m, y⟩ => rfl
      right_inv := fun a => by ext i; fin_cases i <;> rfl }
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
  simp only [Fintype.sum_prod_type]
  rfl

/-- Closed-form observational event probabilities for `frontdoorDirectWitnessSCM`. -/
theorem frontdoor_direct_witness_obs_prob (x m y : Bool) :
    dagEventProb (dagObsDist frontdoorDirectWitnessSCM) {1, 2} (frontdoorVal x x m y) = (1 / 4 : ℝ) ∧
    dagEventProb (dagObsDist frontdoorDirectWitnessSCM) {1} (frontdoorVal x x m y) = (1 / 2 : ℝ) ∧
    dagEventProb (dagObsDist frontdoorDirectWitnessSCM) {1, 2, 3} (frontdoorVal x x m y) =
      if y = x then (3 / 16 : ℝ) else (1 / 16 : ℝ) := by
  have h12 : dagEventProb (dagObsDist frontdoorDirectWitnessSCM) {1, 2} (frontdoorVal x x m y) =
      (1 / 4 : ℝ) := by
    dsimp only [dagEventProb]
    rw [frontdoor_bool_sum]
    cases x <;> cases m <;> simp [dagObsDist, dagJointOfKer, frontdoorDirectWitnessSCM,
      frontdoorVal, dagBernBool, Fin.prod_univ_four, Fintype.sum_bool] <;> norm_num
  have h1 : dagEventProb (dagObsDist frontdoorDirectWitnessSCM) {1} (frontdoorVal x x m y) =
      (1 / 2 : ℝ) := by
    dsimp only [dagEventProb]
    rw [frontdoor_bool_sum]
    cases x <;> simp [dagObsDist, dagJointOfKer, frontdoorDirectWitnessSCM,
      frontdoorVal, dagBernBool, Fin.prod_univ_four, Fintype.sum_bool] <;> norm_num
  have h123 : dagEventProb (dagObsDist frontdoorDirectWitnessSCM) {1, 2, 3} (frontdoorVal x x m y) =
      if y = x then (3 / 16 : ℝ) else (1 / 16 : ℝ) := by
    dsimp only [dagEventProb]
    rw [frontdoor_bool_sum]
    cases x <;> cases m <;> cases y <;> simp [dagObsDist, dagJointOfKer, frontdoorDirectWitnessSCM,
      frontdoorVal, dagBernBool, Fin.prod_univ_four, Fintype.sum_bool] <;> norm_num
  exact ⟨h12, h1, h123⟩

/-- Closed-form `do(X := true)` outcome probability for `frontdoorDirectWitnessSCM`. -/
theorem frontdoor_direct_witness_do_prob :
    dagEventProb (dagDoDist frontdoorDirectWitnessSCM {1} (frontdoorVal true true true true))
      {3} (frontdoorVal true true true true) = (3 / 4 : ℝ) := by
  dsimp only [dagEventProb]
  rw [frontdoor_bool_sum]
  simp [dagDoDist, dagJointOfKer, dagDoKernel, dagDoAssign, frontdoorDirectWitnessSCM,
    frontdoorVal, dagBernBool, diracDist, FiniteProb.diracDist, Fin.prod_univ_four,
    Fintype.sum_bool]
  norm_num

/-- **Frontdoor Direct-Effect Wall (`frontdoor_direct_effect_breaks_formula_wall`):**
When the direct edge `X → Y` is present (`frontdoorDirectWitnessSCM`), full `(X, M)` overlap
holds, yet `P(Y = true | do(X := true)) = 3 / 4 ≠ 1 / 2 = frontdoorFormula(true, true)`. -/
theorem frontdoor_direct_effect_breaks_formula_wall :
    frontdoorOverlap frontdoorDirectWitnessSCM ∧
    dagEventProb (dagDoDist frontdoorDirectWitnessSCM {1} (frontdoorVal true true true true))
      {3} (frontdoorVal true true true true) = (3 / 4 : ℝ) ∧
    frontdoorFormula frontdoorDirectWitnessSCM true true = (1 / 2 : ℝ) := by
  refine ⟨fun x m => ?_, frontdoor_direct_witness_do_prob, ?_⟩
  · rw [(frontdoor_direct_witness_obs_prob x m x).1]
    norm_num
  · dsimp only [frontdoorFormula, dagCondProb]
    have ht_true := frontdoor_direct_witness_obs_prob true true true
    have ht_false := frontdoor_direct_witness_obs_prob true false true
    have hf_true := frontdoor_direct_witness_obs_prob false true true
    have hf_false := frontdoor_direct_witness_obs_prob false false true
    have h21 : ({2} ∪ {1} : Finset (Fin 4)) = {1, 2} := by
      ext i; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    have h312 : ({3} ∪ {1, 2} : Finset (Fin 4)) = {1, 2, 3} := by
      ext i; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [h21, h312, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    rw [ht_true.1, ht_true.2.1, ht_true.2.2, ht_false.1, ht_false.2.1, ht_false.2.2,
      hf_true.1, hf_true.2.1, hf_true.2.2, hf_false.1, hf_false.2.1, hf_false.2.2]
    norm_num

end ProbabilityClosure.CausalDoCalculus




