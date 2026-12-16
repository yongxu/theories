import RecognizedWithoutLabels

/-! Which patterns arise from physical contact? The observer may
receive one of two records; their meanings are fixed for a given
inquiry. What to protect can be specified in several ways. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff
open Composite Finset
universe u v
variable {G : Type u} [Group G] [DecidableEq G] {s : State G} {E : Type v}

structure Scene (s : State G) where
  goal : G
  limit : ℕ
  absent : goal ∉ s
  attainable : common s goal {goal} limit

def costly (d : Scene s) := ¬possibleWhile s s d.goal d.limit

/- The status quo is a distinguishable report. Admitting none
means the record may no longer be relied on. -/
open Classical in
noncomputable def otherReport (r : Request E) : Bool := if r none then false else true

def required (t : E → G → Prop) (r : Request E) (x : G) :=
  ∃ i, r (some i) ∧ t i x

open Classical in
noncomputable def guard (s : State G) (t : E → G → Prop) (r : Request E) :=
  s.filter (required t r)

omit [Group G] [DecidableEq G] in
theorem guarded (t : E → G → Prop) (r : Request E) (x : G) :
    x ∈ guard s t r ↔ x ∈ s ∧ required t r x := by
  classical
  exact mem_filter

omit [Group G] [DecidableEq G] in
theorem belongs (s : State G) (t : E → G → Prop) (r : Request E) : guard s t r ⊆ s :=
  fun _ h => ((guarded t r _).mp h).1

def feasible (d : Scene s) (t : E → G → Prop) (r : Request E) :=
  chooses (guard s t r) s d.goal d.limit false (otherReport r)

def covered (d : Scene s) (t : E → G → Prop) (r : Request E) :=
  ∀ x ∈ actsWith s d.goal, required t r x

theorem allAffected (d : Scene s) (t : E → G → Prop) (r : Request E) :
    actsWith s d.goal ⊆ guard s t r ↔ covered d t r :=
  ⟨fun all x h => ((guarded t r x).mp (all h)).2,
    fun all x h => (guarded t r _).mpr ⟨(mem_filter.mp h).1,all x h⟩⟩

theorem excluded (d : Scene s) (t : E → G → Prop) (r : Request E) :
    ¬feasible d t r ↔ costly d ∧ r none ∧ covered d t r := by
  by_cases cost : costly d
  · rw [and_iff_right cost,← allAffected,feasible,
      exactlyWhen (belongs _ _ r) d.absent d.attainable cost]
    unfold otherReport
    split <;> simp_all
  have single : possibleWhile s s d.goal d.limit := Classical.byContradiction cost
  have good : possibleWhile (guard s t r) s d.goal d.limit := by
    by_contra no
    obtain ⟨block,late,_⟩ := (lossExactly (belongs _ _ r) d.absent d.attainable).mp no
    exact (lossExactly (Subset.refl _) d.absent d.attainable).mpr
      ⟨block,late,filter_subset ..⟩ single
  exact ⟨fun no => (no ((fromRecord (belongs _ _ r) d.absent d.attainable).mpr
    (.inr good))).elim,fun h => (cost h.1).elim⟩

theorem someone {d : Scene s} (h : costly d) : ∃ x, x ∈ actsWith s d.goal := by
  obtain ⟨x,m,y,_,act,e⟩ := immediateOnly (Subset.refl _) d.absent d.attainable h
  exact ⟨x,mem_filter.mpr ⟨m,by rw [← e];exact (parentsAct act).1⟩⟩

def available (W : Scene s → Prop) (t : E → G → Prop) (r : Request E) :=
  ∀ d, W d → feasible d t r

theorem unavailable {W : Scene s → Prop} {t : E → G → Prop} {r : Request E} :
    ¬available W t r ↔ ∃ d, W d ∧ costly d ∧ r none ∧ covered d t r := by
  simp only [available,not_forall,excluded]
  exact ⟨fun ⟨d,w,k⟩ => ⟨d,w,k⟩,fun ⟨d,w,k⟩ => ⟨d,w,k⟩⟩

/-- The same record policy and commitments apply in each candidate
inquiry. The question is public before choosing a plan. This is a
family of alternatives, not yet a sequence of executions. -/
def guarantees [Fintype E] (W : Scene s → Prop) (t : E → G → Prop) : Family E where
  possible := available W t
  finite := by
    classical
    exact ⟨(univ : Finset (Issue E)).toList,fun i _ => by simp⟩
  relax := by
    intro r q known less
    by_contra no
    obtain ⟨d,w,c,k,all⟩ := unavailable.mp no
    apply unavailable.mpr _ known
    refine ⟨d,w,c,less _ k,fun x m => ?_⟩
    obtain ⟨i,h,a⟩ := all x m
    exact ⟨i,less _ h,a⟩
  single := by
    intro i
    by_contra no
    obtain ⟨d,_,c,k,all⟩ := unavailable.mp no
    obtain ⟨x,m⟩ := someone c
    obtain ⟨j,h,_⟩ := all x m
    exact (Option.some_ne_none _) (h.trans k.symm)
  informed := by
    intro d w
    by_contra no
    exact ((excluded _ _ _).mp no).2.1 rfl

theorem recognizableByCoverage [Fintype E] (W : Scene s → Prop) (t : E → G → Prop) :
    fixedByStructure (guarantees W t) ↔
      ∀ i, ∃ d, W d ∧ costly d ∧ ∀ x ∈ actsWith s d.goal, ∃ j, j ≠ i ∧ t j x := by
  rw [invariantIff]
  apply forall_congr'
  intro i
  change ¬available W t (fun e => e ≠ some i) ↔ _
  rw [unavailable]
  simp [covered,required]

end JointDecision.Attempts.Futures.Handoff
