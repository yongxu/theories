import NoPublicClock

/-! If all three use just one rule and both old routes must work,
a physically possible all-zero history eliminates any preassigned
choice of actor. Still, whichever one remains can act alone in time. -/
set_option autoImplicit false
namespace InTime.SharedDecision
open Division.Return.CommonField JointDecision.Attempts Composite
open JointDecision.Raw.Four AtTheReceiver WhoActs

variable {G : Type*} [Group G] [DecidableEq G] {d : Two G} {p q : Past}
    {τ : Release} {n : ℕ} {allowed : (Places → Prop) → Prop}

def singleInTime (τ : Release) (n : ℕ) (allowed : (Places → Prop) → Prop) :=
  ∀ l, allowed l → ∃ i, ¬l i ∧ informed middleHere τ n i ∧
    ∀ j, ¬l j → j = i

theorem anonymousForces (fr : d.Free) (ne : p ≠ q) {f : Rule Places G n}
    (same : anonymous f) (ok : anySurvivors d p q τ allowed f) : singleInTime τ n allowed := by
  intro l loss
  obtain ⟨i,live,go,knows,off⟩ := volunteers fr ne ok l loss
  refine ⟨i,live,knows,fun j present => ?_⟩
  by_contra ji
  exact off j present ji (by simp only [same j i];exact go)

theorem aloneWorks (fr : d.Free) (ne : p ≠ q) (ok : singleInTime τ n allowed) :
    anySurvivors d p q τ allowed (fun _ => readHere (n := n) d p q 2) := by
  have all : ∀ l, allowed l → covers (fun _ => True) τ n l := by
    intro l loss
    obtain ⟨i,live,knows,alone⟩ := ok l loss
    exact ⟨i,live,trivial,knows,fun j here ji => (ji (alone j here)).elim⟩
  simpa using volunteersAct fr ne all

theorem anonymousIff (fr : d.Free) (ne : p ≠ q) :
    (∃ f : Rule Places G n, anonymous f ∧ anySurvivors d p q τ allowed f) ↔
    singleInTime τ n allowed := by
  refine ⟨fun ⟨_,same,ok⟩ => anonymousForces fr ne same ok,fun ok => ?_⟩
  exact ⟨_,fun _ _ => rfl,aloneWorks fr ne ok⟩

end InTime.SharedDecision
