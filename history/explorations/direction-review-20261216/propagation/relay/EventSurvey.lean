import SingleChanges

/-! The required edit property is a theorem for event presentations,
including conflicts of any arity. Reversed edges here compare possible
preparations. They need not be actions available to an experimenter. -/
namespace Intrinsic.System.Presentation
noncomputable section
open Relay
open scoped Classical
universe u v
variable {W : Type u} {E : Type v} {D : System W} (P : D.Presentation E)

def survey : Survey W E Bool := ⟨fun x i => decide (P.seen x i)⟩

theorem reading {x y : W} {i : E} (a : ¬P.seen x i) (b : P.seen y i) :
    P.survey.read x i ≠ P.survey.read y i := by simp [survey,a,b]

theorem edits {x y : W} {allowed : E → Prop} (p : D.Reach x y)
    (a : ∀ i, ¬P.seen x i → P.seen y i → allowed i) :
    P.survey.Moves allowed x y := by
  induction p with
  | refl => exact .stay _
  | @tail y z b step ih =>
    obtain ⟨e,ne,h⟩ := (P.step_iff _ _).mp step
    have first := ih fun i n t => a i n ((h i).mpr (.inl t))
    have old : ¬P.seen x e := fun t => ne ((P.reach_iff _ _).mp b _ t)
    have last := (h e).mpr (.inr rfl)
    refine .next first (a e old last) ⟨P.reading ne last,?_⟩
    intro j different
    have eq := h j
    simp [survey,eq,different]

theorem connected : P.survey.Connected := by
  intro x y
  have down : Down P.net (fun e => P.seen x e ∧ P.seen y e) :=
    fun _ _ p h => ⟨P.down x p h.1,P.down y p h.2⟩
  obtain ⟨z,hz⟩ := P.realize x _ (fun _ h => h.1) down
  have zx := (P.reach_iff z x).mpr fun e h => ((hz e).mp h).1
  have zy := (P.reach_iff z y).mpr fun e h => ((hz e).mp h).2
  refine Survey.Moves.trans (y := z) (Survey.Moves.flip (P.edits zx ?_)) (P.edits zy ?_)
  · exact fun e no a => Ne.symm (P.reading (fun b => no ((hz e).mpr ⟨a,b⟩)) a)
  · exact fun e no b => P.reading (fun a => no ((hz e).mpr ⟨a,b⟩)) b

/-- Conversely every admissible one-event contrast arises from the
original step, in one orientation or the other. -/
theorem edit_iff (x y : W) (i : E) : P.survey.Edit i x y ↔
    (D.step x y ∧ ¬P.seen x i ∧ P.seen y i) ∨
    (D.step y x ∧ ¬P.seen y i ∧ P.seen x i) := by
  have forward {s t : W} (a : P.survey.Edit i s t) (n : ¬P.seen s i) (h : P.seen t i) :
      D.step s t := by
    apply (P.step_iff _ _).mpr
    refine ⟨i,n,fun j => ?_⟩
    by_cases eq : j = i
    · simp [eq,h]
    · have p := a.2 j eq
      have same : P.seen s j ↔ P.seen t j := by simpa [survey] using p
      simp [same,eq]
  have backward {s t : W} (a : D.step s t) (n : ¬P.seen s i) (h : P.seen t i) :
      P.survey.Edit i s t := by
    refine ⟨P.reading n h,fun j ne => ?_⟩
    simp [survey,P.seen_step_iff a n h j,ne]
  constructor
  · intro p
    have q := p.1
    by_cases a : P.seen x i <;> by_cases b : P.seen y i
    · simp [survey,a,b] at q
    · exact .inr ⟨forward p.flip b a,b,a⟩
    · exact .inl ⟨forward p a b,a,b⟩
    · simp [survey,a,b] at q
  · rintro (⟨h,n,b⟩|⟨h,n,b⟩)
    · exact backward h n b
    · exact (backward h n b).flip

end
end Intrinsic.System.Presentation
