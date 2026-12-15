import TwoEarlierChanges

/-! A pair of contacts returns the whole stock and delivers the last bit
to f. The same receiver rule has run since the common two-element seed.
The preparations are counted separately from the encounter and its reply. -/
set_option autoImplicit false
namespace ContinuationChoice.Encounter.Field
open Composite Finset
open JointDecision.Attempts.Futures.Handoff.Four

set_option maxRecDepth 4096
variable {s : Scene M}

def pass (s : Scene M) := touch s (a,f)
def delivered (s : Scene M) := pass (pass s)
def after (s : Scene M) := respond (delivered s) (c,f)

theorem returns (s : Scene M) : (delivered s).stock = s.stock :=
  Composite.undo _ a f

theorem writes (p : Ready s) :
    (delivered s).cell f = ⟨(s.cell f).odd,!(s.cell a).odd⟩ ∧
    (∀ i : M, i ≠ f → i ≠ a*f → (delivered s).cell i = s.cell i) := by
  have on := possible p.present (show enabled fixed a f by decide)
  have again : enabled (pass s).stock a f := stay on
  constructor
  · unfold delivered
    rw [pass,received again,pass,received on,sent on]
  intro i diff other
  by_cases eq : i = a
  · subst i
    rw [delivered,pass,sent again,pass,sent on]
    simp
  exact (away (pass s) i eq diff other).trans (away s i eq diff other)

theorem passage (p : Ready s) :
    Live s.stock [(a,f),(a,f)] ∧ s.stock ⊆ (pass s).stock ∧
    silent s [(a,f),(a,f)] = true ∧
    ((delivered s).cell f |>.last) = decide (v ∈ s.stock) := by
  have on := possible p.present (show enabled fixed a f by decide)
  have again : enabled (pass s).stock a f := stay on
  refine ⟨⟨on,again,trivial⟩,?_,?_,?_⟩
  · change s.stock ⊆ step s.stock a f
    rw [step,if_pos on,Composite.flip,if_neg p.spare]
    exact subset_insert ..
  · cases k : (s.cell a).odd <;> simp [silent,fires,input,on,p.clear,received on,sent on,k]
  · simp [(writes p).1,← p.tracks]

theorem verdict (p : Ready s) :
    fires (delivered s) (c,f) = true ↔ v ∈ s.stock := by
  have on := possible p.present (show enabled fixed c f by decide)
  rw [fires,input,returns,(passage p).2.2.2,(writes p).2 c (by decide) (by decide)]
  simp [on,p.speaker]

theorem correct (p : Ready s) :
    both 1 s.stock c f (fires (delivered s) (c,f)) ∧
    (after s).stock = insert v s.stock ∧
    (fires (delivered s) (c,f) = true → fires (touch (delivered s) (c,f)) (c,f) = false) := by
  have on := possible p.present (show enabled fixed c f by decide)
  refine ⟨(criterion on _).mpr (products.2.1.symm ▸ verdict p),?_,oneReply⟩
  rw [after,executed,returns]
  unfold result
  split
  next yes => rw [undo,insert_eq_of_mem ((verdict p).mp yes)]
  next no =>
    have absent : v ∉ s.stock := fun h => no ((verdict p).mpr h)
    rw [step,if_pos on,products.2.1,Composite.flip,if_neg absent]

/-- The entire history is run with feedback, including all earlier
changes. The receiver of each individual contact uses the same rule. -/
theorem runTogether (L : List Change) :
    let s := arrive L
    let A := history L ++ [(a,f),(a,f)]
    Live source (A ++ [(c,f)]) ∧
    A.foldl respond seed = delivered s ∧
    (A ++ [(c,f)]).foldl respond seed = after s ∧
    s.stock ⊆ (pass s).stock ∧ (delivered s).stock = s.stock ∧
    both 1 s.stock c f (fires (delivered s) (c,f)) ∧
    (after s).stock = insert v s.stock := by
  intro s A
  obtain ⟨real,off,p⟩ := fromStart L
  obtain ⟨use,keep,quiet,_⟩ := passage p
  have same : s.stock = run source (history L) := genuine seed _
  have all : A.foldl respond seed = delivered s := by
    unfold A
    rw [List.foldl_append,quietRun off]
    exact quietRun quiet
  refine ⟨?_,all,?_,keep,returns _,(correct p).1,(correct p).2.1⟩
  · unfold A
    rw [live_append,live_append,Composite.append,← same]
    refine ⟨⟨real,use⟩,?_⟩
    have back : run s.stock [(a,f),(a,f)] = s.stock := returns s
    rw [back]
    exact ⟨possible p.present (by decide : enabled fixed c f),trivial⟩
  · rw [List.foldl_append,all]
    rfl

/-- After the response, can the same preparation be started again?
When c,f just made the missing v, their response was correct, but the
next a,f would be answered in error and kill its own new product. -/
theorem nextAttempt (p : Ready s) :
    (fires (after s) (a,f) = true ↔ v ∉ s.stock) ∧
    (both 1 (after s).stock a f (fires (after s) (a,f)) ↔ v ∈ s.stock) := by
  have on : enabled (delivered s).stock c f := by
    rw [returns]
    exact possible p.present (by decide)
  have good : enabled (after s).stock a f :=
    possible (p.present.trans (by rw [(correct p).2.1];exact subset_insert ..)) (by decide)
  have old : a*f ∉ (after s).stock := by
    rw [(correct p).2.1,mem_insert]
    exact not_or.mpr ⟨by decide,p.spare⟩
  have same (t : Scene M) : (touch t (c,f)).cell a = t.cell a :=
    away t _ (by decide) (by decide) (by decide)
  have sound : fires (after s) (a,f) = true ↔ v ∉ s.stock := by
    rw [fires,input]
    simp only [Bool.and_eq_true,decide_eq_true_eq,good,true_and]
    rw [after,respond]
    split
    next yes =>
      have active : enabled (touch (delivered s) (c,f)).stock c f := stay on
      rw [received active,sent on,(writes p).2 c (by decide) (by decide)]
      simp [p.speaker,(verdict p).mp yes]
    next no =>
      rw [received on,same,(writes p).2 a (by decide) (by decide),
        (writes p).2 c (by decide) (by decide)]
      simp [p.speaker,← p.tracks]
  exact ⟨sound,by rw [criterion good,sound];simp [old]⟩

end ContinuationChoice.Encounter.Field
