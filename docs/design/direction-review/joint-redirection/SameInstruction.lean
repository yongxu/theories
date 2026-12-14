import EachParticipant
import TwoAtATime

/-! Equal local instructions still belong to two people. For
every choice of comparison by one, the other can independently
make the same choice. That is an admissible order, even though
some other orders may succeed. -/
set_option autoImplicit false
namespace InTime.Arrivals
open SharedDecision Composite JointDecision.Arrival Finset JointDecision.Attempts
noncomputable section
variable {G : Type*} [Group G] [DecidableEq G] {cmd : Local G} {i j : Places}

theorem successive (z : Current G) (job : Assignment G) (a : Try Past)
    (ne : i ≠ j) (same : z.stage i = z.stage j) :
    let y := advance (advance z i job a) j job a
    y.stock = z.stock ∧ y.stage i = y.stage j ∧
      ∀ l, l ≠ i → l ≠ j → y.stage l = z.stage l := by
  dsimp only [advance]
  refine ⟨Composite.undo ..,?_,?_⟩
  · simp only [Function.update_of_ne ne,Function.update_self,Function.update_of_ne ne.symm,same]
    simp only [againEnabled]
  intro l li lj
  simp only [Function.update_of_ne li,Function.update_of_ne lj]

theorem toSilence (ne : i ≠ j) (shared : cmd i = cmd j) (z : Current G)
    (same : z.stage i = z.stage j)
    (others : ∀ l, l ≠ i → l ≠ j → z.stage l = .finished) :
    ∃ k w, Took cmd z k w ∧ ended cmd w ∧ w.stock = z.stock := by
  by_cases done : ended cmd z
  · exact ⟨_,_,.here,done,rfl⟩
  have canBoth : ∃ job a, cmd i = some job ∧ allowed (z.stage i) a := by
    unfold ended at done
    push Not at done
    obtain ⟨l,job,got,a,can⟩ := done
    by_cases li : l = i
    · subst l;exact ⟨_,_,got,can⟩
    by_cases lj : l = j
    · subst l;exact ⟨_,_,shared.trans got,same.symm ▸ can⟩
    rw [others l li lj] at can
    exact (neverFinished can).elim
  obtain ⟨job,a,got,can⟩ := canBoth
  let u := advance z i job a
  have second : allowed (u.stage j) a := by
    simp only [u,advance,Function.update_of_ne ne.symm,← same]
    exact can
  have first : Took cmd z 1 u := Took.add .here got can
  have two := first.add (shared.symm.trans got) second
  obtain ⟨stock,eq,untouched⟩ := successive z job a ne same
  obtain ⟨k,w,tail,h,endEq⟩ := toSilence ne shared (advance u j job a) eq
    (fun l li lj => (untouched l li lj).trans (others l li lj))
  exact ⟨_,w,followedBy two tail,h,endEq.trans stock⟩
termination_by remaining z
decreasing_by exact (drops u j job second).trans (drops z i job can)

theorem collision (ne : i ≠ j) (shared : cmd i = cmd j) (s : State G) :
    ∃ k w, Took cmd (beginAt cmd {i,j} s) k w ∧ ended cmd w ∧ w.stock = s := by
  have e : (beginAt cmd {i,j} s).stage i = (beginAt cmd {i,j} s).stage j := by
    simp [beginAt,shared]
  exact toSilence ne shared _ e (fun l li lj => by simp [beginAt,li,lj])

end
end InTime.Arrivals
