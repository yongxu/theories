import SingleCompletion

/-!
# A dual finite cover for single experiments

For a known product, failure of any one selected use can be combined
into failure of a single well-founded diagram. Use the existing
catalogue of *common* feasible experiments, avoiding a size restriction
on the family of experiments being combined.
-/
set_option autoImplicit false
namespace FailureCover

open SingleCompletion EvidenceClosure FiniteEvidence PatternClosure
open DiagramEvidence ContinuationChoice Intrinsic.Formation
universe u v w
variable {H : Type v} {T : Type w} {Y : H → T → Prop}
  {S : Type u} {P : S → Type u} {V : Type u} {R : Law P V} {X : H → V → Prop}

def fails (Y : H → T → Prop) (a : H) (t : T) := ¬ Y a t

theorem dual :
    Complete Y Y ↔ Complete (fails Y) (fails Y) := by
  constructor
  · rintro all p approx ⟨y,m⟩ ⟨x,n⟩
    have a : Approx (fun _ => True) Y (fun z => ¬ p z) := by
      intro xs
      obtain ⟨t,_,eq⟩ := approx xs
      exact ⟨t,trivial,fun z u => ⟨fun h v => (eq z u).mpr v h,
        fun h => Classical.byContradiction fun v => h ((eq z u).mp v)⟩⟩
    obtain ⟨t,h⟩ := all _ a ⟨x,n⟩ ⟨y,fun k => k m⟩
    exact ⟨t,fun z => ⟨fun k => Classical.byContradiction fun v => k ((h z).mpr v),
      fun k v => (h z).mp v k⟩⟩
  · rintro all p approx ⟨x,m⟩ ⟨y,n⟩
    have a : Approx (fun _ => True) (fails Y) (fun z => ¬ p z) := by
      intro xs
      obtain ⟨t,_,eq⟩ := approx xs
      exact ⟨t,trivial,fun z u => not_congr (eq z u)⟩
    obtain ⟨t,h⟩ := all _ a ⟨y,n⟩ ⟨x,fun k => k m⟩
    exact ⟨t,fun z => ⟨fun k => Classical.byContradiction fun v => (h z).mpr v k,
      fun k => Classical.byContradiction fun v => (h z).mp v k⟩⟩

/-- The catalogue of the products that permit all the selected diagrams
is itself a test. It fails at v exactly when some selected diagram does. -/
def permits (R : Law P V) (A : Test P → Prop) (v : V) :=
  ∀ D, A D → D.graph.Feasible (pin R v)

def meet (R : Law P V) (A : Test P → Prop) : Test P :=
  let i := allInputs R (permits R A)
  ⟨_,catalogue i,catalogue_wf i⟩

theorem meetIff (A : Test P → Prop) (v : V) :
    (meet R A).graph.Feasible (pin R v) ↔ permits R A v := by
  constructor
  · intro ok D m
    have all : EachUse R (permits R A) D.graph := fun _ p => p D m
    exact (catalogue_iff (allInputs R (permits R A)) (pin R v)).mp ok _ D.graph D.wf
      ((eachUse_iff_feasible_together _ _ _).mp all)
  · intro h
    exact (eachUse_iff_feasible_together _ _ _).mpr
      (catalogue_feasible (allInputs R (permits R A))) v h

/-- One actual product of each option can do everything any of its
products can do. The option may supply many other products. -/
def Greatest (R : Law P V) (X : H → V → Prop) :=
  ∀ x, ∃ v, X x v ∧ ∀ w, X x w → Relabels R w v

theorem small (top : Greatest R X) : ∀ a, Basis R (X a) := by
  intro a
  obtain ⟨v,h,m⟩ := top a
  exact ⟨[v],fun w p => ⟨v,.head _,h,m w p⟩⟩

theorem identified (top : Greatest R X) (a : H) (A : Test P → Prop) :
    usable R X a (meet R A) ↔ ∀ D, A D → usable R X a D := by
  constructor
  · rintro ⟨v,m,h⟩ D n
    exact ⟨v,m,(meetIff _ _).mp h D n⟩
  · intro all
    obtain ⟨v,m,sub⟩ := top a
    refine ⟨v,m,(meetIff _ _).mpr ?_⟩
    intro D n
    obtain ⟨w,p,ok⟩ := all D n
    exact (relabels_iff R w v).mp (sub w p) _ _ D.wf ok

theorem generates (R : Law P V) (top : Greatest R X) :
    Generates (fails (usable R X)) (fun _ => True) (fails (usable R X)) := by
  refine ⟨fun t _ _ p => ⟨t,p,fun _ => id⟩,fun A => ⟨meet R A,trivial,fun x => ?_⟩⟩
  unfold fails
  rw [identified top]
  constructor
  · exact fun no => Classical.byContradiction fun miss => no fun t m =>
      Classical.byContradiction fun n => miss ⟨t,n,m⟩
  · exact fun ⟨t,n,m⟩ all => n (all t m)

theorem dualIff (top : Greatest R X) :
    Complete (usable R X) (usable R X) ↔ FiniteCovers (fails (usable R X)) := by
  rw [dual,PatternClosure.coversIff (generates R top)]
  exact ⟨fun h p a m n => let ⟨t,e⟩ := h p a m n; ⟨t,trivial,e⟩,
    fun h p a m n => let ⟨t,_,e⟩ := h p a m n; ⟨t,e⟩⟩

theorem approxIff (ports : FinitePorts P) (out : FiniteOutputs R)
    (supply : ∀ a, Basis R (X a)) (p : H → Prop) :
    Approx (fun _ => True) (part R X) p ↔ Approx (fun _ => True) (usable R X) p := by
  constructor
  · intro approx xs
    obtain ⟨t,_,eq⟩ := approx xs
    exact ⟨⟨_,t.diag,t.wf⟩,trivial,eq⟩
  · intro approx xs
    obtain ⟨D,_,eq⟩ := approx xs
    obtain ⟨t,m⟩ := DiagramMatch.realize ports out (U := fun a => a ∈ xs)
      (fun a _ => supply a) ⟨xs,fun _ h => h⟩ D
    exact ⟨t,trivial,fun a h => (m a h).trans (eq a h)⟩

def Exact (R : Law P V) (X : H → V → Prop) :=
  ∀ K, RecordLimit.Menus K → (CommonTest.Raw (usable R X) K ↔
    RecordLimit.Fragments (part R X) K)

theorem exactIff (ports : FinitePorts P) (out : FiniteOutputs R)
    (supply : ∀ a, Basis R (X a)) :
    Exact R X ↔ Complete (usable R X) (usable R X) := by
  unfold Exact
  rw [SingleCompletion.exact ports out supply]
  exact ⟨fun h p a => h p ((approxIff ports out supply p).mpr a),
    fun h p a => h p ((approxIff ports out supply p).mp a)⟩

theorem boundary (ports : FinitePorts P) (out : FiniteOutputs R)
    (top : Greatest R X) :
    Exact R X ↔ FiniteCovers (fails (usable R X)) :=
  (exactIff ports out (small top)).trans (dualIff top)

/-- Compactness of failure means any implication from common usability
already follows from a finite subset of its premises. -/
theorem meaning (U : H → Prop) (x : H) :
    Covers (fails Y) U x ↔
      ∀ t, (∀ a, U a → Y a t) → Y x t := by
  constructor
  · intro h t all
    exact Classical.byContradiction fun no =>
      let ⟨a,m,bad⟩ := h t no
      bad (all a m)
  · intro h t bad
    exact Classical.byContradiction fun no =>
      bad (h t fun a m => Classical.byContradiction fun n => no ⟨a,m,n⟩)

#print axioms dual
#print axioms meetIff
#print axioms small
#print axioms identified
#print axioms generates
#print axioms dualIff
#print axioms approxIff
#print axioms exactIff
#print axioms boundary
#print axioms meaning

end FailureCover
