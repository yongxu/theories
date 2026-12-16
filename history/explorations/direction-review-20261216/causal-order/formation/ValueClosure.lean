import FiniteWiring
import FiniteChoice
import FiniteRange

/-!
# ValueClosure: Compactness and Closure Characterization of Robust Change

Under `FinitePorts P` (each constructor has finitely many input ports) and
`FiniteOutputs R` (each fixed constructor and input tuple permits finitely many
outputs), global feasibility of an arbitrary well-founded diagram reduces to
feasibility on its finitely covered downward-closed restrictions. No finiteness
of the diagram, carrier `V`, or constructor set `S` is assumed, and `V` need
not be inhabited.

- `feasible_iff_finite_restrictions` reduces `D.Feasible R` on any well-founded
  diagram `D` to feasibility of all finitely covered downward-closed
  restrictions `D.restrict hc root`, via `compact_assignments` and
  `partial_ranges_law`.
- `allWirings_iff_finite` deduces `AllWirings R ↔ AllFiniteWirings R`.
- `closedValues_iff_no_robustChange` and `robustChange_iff_no_closedValues`
  characterize `RobustChange R` as the absence of a closed set of reachable
  values under all enabled activities (`ClosedValues R`).
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S : Type u} {P : S → Type u} {V N : Type u}

/-- Under finite input ports and pointwise finite output branching, a
well-founded diagram (possibly infinite or uncountable, without assuming `V` is
inhabited) is feasible under `R` if and only if every finitely covered
downward-closed restriction of it is feasible under `R`. -/
theorem feasible_iff_finite_restrictions (D : Diagram P N) (R : Law P V)
    (hw : WellFounded D.Earlier) (hp : FinitePorts P) (hr : FiniteOutputs R) :
    D.Feasible R ↔
      ∀ (A : N → Prop) (hc : D.Closed A), Covered A →
        ∀ root : {m // A m}, (D.restrict hc root).Feasible R := by
  constructor
  · rintro ⟨f, hf⟩ A hc _ root
    exact (D.restrict_feasible_iff hc root R).mpr ⟨f, fun n _ => hf n⟩
  · intro hfin
    let dom : N → List V := fun n => Classical.choose (partial_ranges_law hp hr D n (hw.apply n))
    have hdom : ∀ (n : N) (A : N → Prop), D.Closed A → A n → ∀ f, D.RunsOn R A f → f n ∈ dom n :=
      fun n => Classical.choose_spec (partial_ranges_law hp hr D n (hw.apply n))
    let rule : N → (N → V) → Prop :=
      fun n f => R (D.op n) (fun i => f (D.src n i)) (f n)
    have hloc : ∀ k : N, ∃ iset : List N,
        ∀ f g : N → V, (∀ i, i ∈ iset → f i = g i) → rule k f → rule k g := by
      intro k
      rcases hp (D.op k) with ⟨ports, hports⟩
      refine ⟨k :: ports.map (D.src k), fun f g heq hkf => ?_⟩
      have hfk : f k = g k := heq k (List.mem_cons.mpr (Or.inl rfl))
      have hsrc : (fun i => f (D.src k i)) = (fun i => g (D.src k i)) :=
        funext fun i =>
          heq (D.src k i) (List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨i, hports i, rfl⟩)))
      change R (D.op k) (fun i => g (D.src k i)) (g k)
      rw [← hsrc, ← hfk]
      exact hkf
    have hfinite : ∀ (xs : List N) (ks : List N),
        ∃ f : N → V, (∀ i, i ∈ xs → f i ∈ dom i) ∧ ∀ k, k ∈ ks → rule k f := by
      intro xs ks
      rcases finite_closed_cover_gen hp D hw (D.root :: (xs ++ ks)) with ⟨A, hcl, hcov, hmem⟩
      have hroot : A D.root := hmem D.root (List.mem_cons.mpr (Or.inl rfl))
      have hrf : (D.restrict hcl ⟨D.root, hroot⟩).Feasible R := hfin A hcl hcov ⟨D.root, hroot⟩
      rcases (D.restrict_feasible_iff hcl ⟨D.root, hroot⟩ R).mp hrf with ⟨f, hrun⟩
      refine ⟨f, ?_, ?_⟩
      · intro i hi
        have hAi : A i := hmem i (List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inl hi))))
        exact hdom i A hcl hAi f hrun
      · intro k hk
        have hAk : A k := hmem k (List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inr hk))))
        exact hrun k hAk
    rcases compact_assignments dom rule hloc hfinite with ⟨f, _, hf⟩
    exact ⟨f, hf⟩

/-- Under finite input ports and pointwise finite output branching, feasibility
of all well-founded enabled wirings is equivalent to feasibility of all finite
well-founded enabled wirings. -/
theorem allWirings_iff_finite (R : Law P V) (hp : FinitePorts P) (hr : FiniteOutputs R) :
    AllWirings R ↔ AllFiniteWirings R := by
  constructor
  · intro hall M D hw _ hen
    exact hall M D hw hen
  · intro hfin M D hw hen
    refine (feasible_iff_finite_restrictions D R hw hp hr).mpr ?_
    intro A hc hcov root
    exact hfin {m // A m} (D.restrict hc root) (D.restrict_wf hc root hw)
      (covered_subtype hcov root) (fun x => hen x.val)

/-- Under finite input ports and pointwise finite output branching, there exists
a closed set of reachable values under all enabled activities if and only if
robust change fails. -/
theorem closedValues_iff_no_robustChange (R : Law P V) (hp : FinitePorts P) (hr : FiniteOutputs R) :
    ClosedValues R ↔ ¬ RobustChange R := by
  constructor
  · intro h
    exact AllExtensions.no_robustChange
      (AllWirings.extensions ((closedValues_iff_allWirings R).mp h))
  · intro h
    have hext : AllExtensions R := (no_robustChange_iff_allExtensions R hp).mp h
    have hall : AllWirings R := (allWirings_iff_finite R hp hr).mpr (AllExtensions.finiteWirings hext)
    exact (closedValues_iff_allWirings R).mpr hall

/-- Under finite input ports and pointwise finite output branching, robust
change holds if and only if no set of reachable values is closed under all
enabled activities. -/
theorem robustChange_iff_no_closedValues (R : Law P V) (hp : FinitePorts P) (hr : FiniteOutputs R) :
    RobustChange R ↔ ¬ ClosedValues R := by
  have h := closedValues_iff_no_robustChange R hp hr
  constructor
  · intro hrc hcl
    exact (h.mp hcl) hrc
  · intro hncl
    exact Classical.byContradiction fun hnrc => hncl (h.mpr hnrc)

end Intrinsic.Formation
