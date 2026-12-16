import AfterAStandingOffer

/-! Moving a pending contact across another can change memory even when the material agrees. Separation of the actual sites suffices to preserve both. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Shared.Standing

variable {a b : G} {μ : Field G}

def sites (x y : G) : State G := {x,y,x*y}
def freeOf (x y : G) (L : Script G) :=
  ∀ t ∈ L, Disjoint (sites x y) (sites t.1 t.2)

theorem out (μ : Field G) (hz : z ∉ sites x y) : exchange μ x y z = μ z := by
  simp only [sites,mem_insert,mem_singleton,not_or] at hz
  exact untouched _ _ hz.1 hz.2.1 hz.2.2

theorem remains (sep : Disjoint (sites x y) (sites a b))
    (on : enabled s x y) : enabled (step s a b) x y := by
  have ne : ∀ z ∈ sites x y, z ≠ a*b :=
    fun z m eq => disjoint_left.mp sep m (by simp [sites,eq])
  exact ⟨(notChanged s (ne x (by simp [sites]))).mpr on.1,
    (notChanged s (ne y (by simp [sites]))).mpr on.2.1,on.2.2⟩

theorem remembers (μ : Field G) (sep : Disjoint (sites x y) (sites a b)) :
    exchange (exchange μ x y) a b = exchange (exchange μ a b) x y := by
  have quiet (i : G) (m : i ∈ sites a b) : exchange μ x y i = μ i :=
    out μ (fun old => disjoint_left.mp sep old m)
  have quiet' (i : G) (m : i ∈ sites x y) : exchange μ a b i = μ i :=
    out μ (fun old => disjoint_left.mp sep m old)
  funext i
  by_cases part : i ∈ sites x y
  · rw [out _ (show i ∉ sites a b from fun s => disjoint_left.mp sep part s)]
    unfold exchange
    have l := quiet' x (by simp [sites])
    have r := quiet' y (by simp [sites])
    have p := quiet' i part
    unfold exchange at l r p
    rw [l,r,p]
  rw [out _ part]
  have l := quiet a (by simp [sites])
  have r := quiet b (by simp [sites])
  have p := out μ part
  unfold exchange at *
  rw [l,r,p]

theorem commute (μ : Field G) (sep : Disjoint (sites x y) (sites a b))
    (on : enabled s x y) (other : enabled s a b) :
    step (step s x y) a b = step (step s a b) x y ∧
    tick (step s x y) (tick s μ x y) a b =
      tick (step s a b) (tick s μ a b) x y := by
  constructor
  · rw [step,if_pos (remains sep.symm other),step,if_pos on,step,if_pos (remains sep on),
      step,if_pos other,interchange]
  rw [tick,if_pos (remains sep.symm other),tick,if_pos on,tick,if_pos (remains sep on),
    tick,if_pos other,remembers _ sep]

theorem independent (sep : freeOf x y L) (on : enabled s x y) (all : Live s L) :
    Live (step s x y) L ∧ enabled (run s L) x y := by
  induction L generalizing s with
  | nil => exact ⟨trivial,on⟩
  | cons p L ih =>
    obtain ⟨a,b⟩ := p
    have d : Disjoint (sites x y) (sites a b) := sep (a,b) (List.mem_cons_self ..)
    have tail : freeOf x y L := fun i m => sep i (List.mem_cons_of_mem _ m)
    obtain ⟨later,still⟩ := ih tail (remains d on) all.2
    refine ⟨⟨remains d.symm all.1,?_⟩,still⟩
    rwa [(commute (fun _ => fresh) d on all.1).1]

theorem leaveOffer (sep : Disjoint (sites x y) (sites a b)) (on : enabled s a b) :
    update s {(x,y)} a b = {(x,y)} := by
  have notSame : (x,y) ≠ (a,b) := by
    rintro eq
    cases eq
    exact disjoint_left.mp sep (show x ∈ sites x y by simp [sites]) (by simp [sites])
  have no : y ≠ a*b := fun eq => disjoint_left.mp sep
    (show y ∈ sites x y by simp [sites]) (by simp [sites,eq])
  rw [update,if_pos on,erase_eq_of_notMem (by simpa using notSame.symm)]
  simp [no]

end Handoff.Shared.Standing

end JointDecision.Attempts.Futures
