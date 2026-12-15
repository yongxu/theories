import CommonOpportunity

/-! Forced to pass through z, or able to bypass it? Characterize
every positive goal and deadline, including arbitrary intermediates.
A first test and two fixed continuations suffice whenever ANY plan
works, with no initial observation of the stock. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s goal : State G} {z : G}
  {n : ℕ}

def oneReading (s : State G) (z : G) (goal : State G) (n : ℕ) :=
  ∃ tree : Plan G, ((∃ L, tree = fixed L) ∨
    (∃ x A B, tree = Plan.ask x z (fixed A) (fixed B))) ∧
      goal ⊆ finish s n tree ∧ goal ⊆ finish (insert z s) n tree

theorem bypass (h : avoids s z goal n) : oneReading s z goal n := by
  obtain ⟨L,len,h,out⟩ := h
  obtain ⟨M,adds,b,eq⟩ := harvest (Subset.refl s) L
  rw [union_eq_right.mpr (startSub ..)] at eq
  have enough := b.trans len
  refine ⟨fixed M,.inl ⟨M,rfl⟩,?_,?_⟩
  · rw [finish,fixedPath _ _ _ enough,eq]
    exact h.trans (endSub ..)
  rw [finish,fixedPath _ _ _ enough,unchanged adds (by rw [eq];exact out),eq]
  exact (h.trans (endSub ..)).trans (subset_insert ..)

/-- If z appears on the chosen way, it is itself a usable
test. On a hit, first undo the test. Having z already saves
one production, paying exactly for this restoration. -/
theorem withSlack (out : z ∉ s) (h : sooner s goal n) : oneReading s z goal n := by
  obtain ⟨L,len,needs⟩ := h
  by_cases used : z ∈ seen s L
  · obtain ⟨x,here,act⟩ := canTest out used
    obtain ⟨A,okA,bA,eA⟩ := harvest (Subset.refl s) L
    obtain ⟨B,okB,_,eB⟩ := harvest (subset_insert z s) L
    rw [union_eq_right.mpr (startSub ..)] at eA
    rw [union_eq_right.mpr (insert_subset used (startSub ..))] at eB
    have left := (sizeOf okA).1
    have right := (sizeOf okB).1
    rw [eA] at left
    rw [eB,card_insert_of_notMem out] at right
    have off : ¬enabled s x z := fun e => out e.2.1
    have on : enabled (insert z s) x z := ⟨mem_insert_of_mem here,mem_insert_self ..,act⟩
    cases n with
    | zero => omega
    | succ k =>
      refine ⟨Plan.ask x z (fixed ((x,z)::B)) (fixed A),.inr ⟨x,_,_,rfl⟩,?_,?_⟩
      · rw [finish,path,if_neg off,fixedPath _ _ _ (by omega),run,step,if_neg off,eA]
        exact needs.trans (endSub ..)
      rw [finish,path,if_pos on,fixedPath _ _ _ (by rw [List.length_cons];omega),
        run,run,Composite.undo,eB]
      exact needs.trans (endSub ..)
  exact bypass ⟨L,len.le,needs,used⟩

theorem commonIff (out : z ∉ s) :
    common s z goal n ↔ avoids s z goal n ∨ sooner s goal n := by
  refine ⟨forcedChoice out,fun h => ?_⟩
  obtain ⟨tree,_,a,b⟩ := h.elim bypass (withSlack out)
  exact ⟨tree,a,b⟩

theorem oneSuffices (out : z ∉ s) : common s z goal n ↔ oneReading s z goal n :=
  ⟨fun h => ((commonIff out).mp h).elim bypass (withSlack out),fun ⟨tree,_,a,b⟩ => ⟨tree,a,b⟩⟩

theorem atMostOneMore (out : z ∉ s) (h : within s goal n) : common s z goal (n+1) := by
  obtain ⟨L,len,v⟩ := h
  exact (commonIff out).mpr (.inr ⟨L,Nat.lt_succ_of_le len,v⟩)

/-- Every old guarantee up to n is retained exactly when the
varying item cannot itself be made within that horizon. -/
def allKept (s : State G) (z : G) (n : ℕ) :=
  ∀ goal, ∀ m ≤ n, within s goal m → common s z goal m

theorem boundary (out : z ∉ s) : allKept s z n ↔ ¬within s {z} n := by
  constructor
  · intro all h
    have yes : ∃ k, within s {z} k := ⟨n,h⟩
    classical
    have d := Nat.find_spec yes
    rcases forcedChoice out (all {z} _ (Nat.find_min' yes h) d) with
      ⟨L,_,contains,miss⟩|⟨L,short,contains⟩
    · exact miss (endSub _ _ (contains (mem_singleton_self _)))
    exact (Nat.find_min yes short) ⟨L,le_rfl,contains⟩
  rintro no goal m b ⟨L,len,h⟩
  apply (commonIff out).mpr
  left
  refine ⟨L,len,h,?_⟩
  intro seenZ
  obtain ⟨M,_,mLen,endM⟩ := harvest (Subset.refl s) L
  apply no
  refine ⟨M,mLen.trans (len.trans b),?_⟩
  rw [endM,singleton_subset_iff]
  exact mem_union.mpr (.inr seenZ)

end JointDecision.Attempts.Futures
