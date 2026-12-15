import NoCompetitionAtAll

/-! The earlier responder keeps its role throughout, including any prefix where a partner is absent. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Shared.Inquiry

open Concern.Arrangements
variable {R F : Rule G}

namespace Neighbors

def unheard (m : Option Tag) := m.all (fun t => !t.sent)
def quiet (r : Trio) := r.left.level = 0 ∧ unheard r.near ∧ unheard r.far

theorem quietFlip {r : Trio} (h : quiet r) : quiet r.other := ⟨h.1,h.2.2,h.2.1⟩

theorem quietNear {r : Trio} (h : quiet r) (p q : Bool) : quiet (callNear p q r) := by
  rcases r with ⟨x,y,z⟩
  cases y with
  | none => exact h
  | some t =>
    refine ⟨h.1,h.2.1,?_⟩
    cases z <;> cases p <;> cases q <;> first | exact h.2.2 | rfl

theorem quietAfter {r : Trio} (h : quiet r) (A : Effects) (p : List (Bool × Slot)) :
    quiet (finalView A r p) := by
  induction p generalizing r with
  | nil => exact h
  | cons time rest ih =>
    rcases time with ⟨b,s⟩
    rw [progress]
    apply ih
    cases pick b s r with
    | idle => exact h
    | first => exact quietNear h _ _
    | other => exact quietFlip (quietNear (quietFlip h) _ _)

omit [Group G] in
theorem nowSilent {i : G} {μ : Field G} (inS : i ∈ s) (h : unheard (present s μ i)) :
    live (μ i) = false := by
  simp [unheard,present,inS] at h
  simp [live,h]

omit [Group G] in
theorem fixedResponse {a b : Lot G} (h : confined x y z a b)
    (was : quiet (view a x y z)) (now : quiet (view b x y z)) (i : G) :
    (i ∈ b.stock ∧ live (b.marks i)) ↔ (i ∈ a.stock ∧ live (a.marks i)) := by
  by_cases eq : i = x
  · subst i
    have l : (a.marks x).level = 0 := was.1
    have r : (b.marks x).level = 0 := now.1
    simp [live,l,r]
  by_cases ey : i = y
  · subst i
    constructor
    · intro e
      exact False.elim (Bool.noConfusion ((nowSilent e.1 now.2.1).symm.trans e.2))
    intro e
    exact False.elim (Bool.noConfusion ((nowSilent e.1 was.2.1).symm.trans e.2))
  by_cases ez : i = z
  · subst i
    constructor
    · intro e
      exact False.elim (Bool.noConfusion ((nowSilent e.1 now.2.2).symm.trans e.2))
    intro e
    exact False.elim (Bool.noConfusion ((nowSilent e.1 was.2.2).symm.trans e.2))
  rw [h.rest _ ey ez,h.history _ eq ey ez]

theorem along {a : Lot G} (on : AtTwo a.stock x y z) (init : quiet (view a x y z))
    (R : Rule G) (reset : Call G → Bool) (p : List (Bool × Slot)) :
    let t := session R reset x y z a p
    t.stock ⊆ a.stock ∧
    (Standing.update t.stock ∅ x y = ∅ ∧ Standing.update t.stock ∅ x z = ∅) ∧
    ∀ i, (i ∈ t.stock ∧ live (t.marks i)) ↔ (i ∈ a.stock ∧ live (a.marks i)) := by
  obtain ⟨kept,eq⟩ := completeRun on p R reset
  refine ⟨?_,noNotes on kept.seen,fixedResponse kept init (eq.symm ▸ quietAfter init _ _)⟩
  intro i hi
  by_cases ey : i = y
  · subst i;exact on.start.2.1
  by_cases ez : i = z
  · subst i;exact on.far
  exact (kept.rest i ey ez).mp hi

end Neighbors

end Handoff.Shared.Inquiry

end JointDecision.Attempts.Futures
