import KeepWhatTheCallRemoves

/-! Every live contact of the old eight. Exactly the eight other products work for every previously costly question. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Four
open Composite Finset Several
set_option maxRecDepth 4096

def costlyGoals : State M := {u,v,w}

theorem together : Alternatives stock costlyGoals := by
  apply ofInquiries (by decide)
  intro z h
  rcases mem_insert.mp h with eq|h
  · exact ⟨left,each.1,eq.symm⟩
  rcases mem_insert.mp h with eq|h
  · exact ⟨right,each.2,eq.symm⟩
  exact ⟨third,allEight.2,(mem_singleton.mp h).symm⟩

def tried := (stock ×ˢ stock).filter fun c => c.1*c.2 ≠ c.2*c.1
def useful := tried.filter fun c => c.1*c.2 ∉ costlyGoals
def outcomes := useful.image fun c => c.1*c.2

set_option maxHeartbeats 1600000 in
theorem allEightPartners : tried.card = 48 ∧ useful.card = 32 ∧ outcomes.card = 8 ∧
    tool ∈ outcomes ∧ f*g ∈ outcomes ∧ tool ≠ f*g ∧
    ∀ k ∈ outcomes, k ∉ stock ∪ costlyGoals ∧
      ∀ z ∈ costlyGoals, k*z ≠ z*k := by decide

theorem nameNeeded {B : Type*} (label : M → B) :
    forEachExtra stock costlyGoals (fun k => k ∈ outcomes) label ↔
      Set.InjOn label {k | k ∈ outcomes} := by
  have all := allEightPartners.2.2.2.2.2.2
  rw [exactlyWhich together ⟨u,by decide⟩ (fun _ hk => (all _ hk).1)]
  exact and_iff_left (fun _ hk => (all _ hk).2)

/-- This conclusion needs only the four attainable deliveries.
For the lower bound it suffices to ask one fixed question,
and we may waive protection of every new item. -/
theorem oneQuestion {B : Type*} (label : M → B) (i : Bool)
    (ok : ∃ D : B → Plan M, ∀ k ∈ outcomes, ∀ ij : Early,
      fulfills stock (insert k (actual ij.val)) (goal i) 2 (D (label k))) :
    Set.InjOn label {k | k ∈ outcomes} := by
  obtain ⟨D,ok⟩ := ok
  have all (k) (hk : k ∈ outcomes) (h : History) :
      fulfills stock (insert k (delivered stock goal h)) (goal i) 2 (D (label k)) := by
    obtain ⟨ij,rfl⟩ := everyEarlierResult h
    rw [← liveHistories]
    exact ok k hk ij
  have ne (k) (hk : k ∈ outcomes) : k ≠ goal i := by
    intro e
    have h := (allEightPartners.2.2.2.2.2.2 _ hk).1
    rw [e] at h
    exact h (mem_union_right _ (by cases i <;> decide))
  have low (k) (hk : k ∈ outcomes) := all k hk (false,false)
  have high (k) (hk : k ∈ outcomes) := all k hk (!i,i)
  simp only [show delivered stock goal (false,false) = stock by decide] at low
  simp only [show delivered stock goal (!i,i) = insert (goal i) stock by cases i <;> decide,
    insert_comm _ (goal i)] at high
  intro k hk r hr eq
  have l := low k hk
  have h := high k hk
  rw [eq] at l h
  exact (sameContact (show goal i ∉ stock by cases i <;> decide)
    (paired.origins.closes _ (member _ i)) (ne _ hk) (ne _ hr) l h (low _ hr) (high _ hr)).1

theorem noExactAtThree (i : Bool) :
    ¬∃ p, ∀ ij : Early, let t := actual ij.val
                       endsAt t t (insert (goal i) t) 3 p := by
  rintro ⟨p,ok⟩
  have all (h : History) : let t := delivered stock goal h
                           endsAt t t (insert (goal i) t) 3 p := by
    obtain ⟨ij,rfl⟩ := everyEarlierResult h
    rw [← liveHistories]
    exact ok ij
  have out : goal i ∉ stock := by cases i <;> decide
  apply noSecondTest (Subset.refl _) out (paired.origins.closes _ (member _ i))
  apply (clearIff (n := 3) (Subset.refl _) out).mp
  have l := all (false,false)
  have r := all (!i,i)
  simp only [show delivered stock goal (false,false) = stock by decide] at l
  simp only [show delivered stock goal (!i,i) = insert (goal i) stock by cases i <;> decide,
    insert_idem] at r
  exact ⟨p,l,throughDeadline (fun _ h => (subset_insert ..).trans (keptAt r.1 h)),r.2⟩

end JointDecision.Attempts.Futures.Handoff.Four
