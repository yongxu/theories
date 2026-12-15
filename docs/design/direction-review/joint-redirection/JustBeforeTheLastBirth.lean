import AtTheEarliestDeadline

/-! Erase the missed attempt from the shortest lower path. The
remaining last creation must be the requested product itself. The
material just before it is ready for both a question and an answer. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

theorem adding.app (a : adding s L) (b : adding (run s L) K) :
    adding s (L ++ K) := by
  induction L generalizing s with
  | nil => exact b
  | cons c L ih =>
    obtain ⟨x,y⟩ := c
    obtain ⟨on,no,more⟩ := a
    rw [run,inserted on no] at b
    exact ⟨on,no,ih more b⟩

omit [DecidableEq G] in
theorem blockedBy.prior (sub : s ⊆ t) (yes : blockedBy P t z) : blockedBy P s z :=
  fun x h => yes x (sub h)

theorem lastIsTarget (sub : P ⊆ s) (first : firstEnough P s z n)
    (timing : (L ++ (K ++ [(x,y)])).length + 1 = n)
    (missing : z ∉ seen s L) (openHere : ¬blockedBy P (run s L) z)
    (growth : adding s (L ++ (K ++ [(x,y)])))
    (there : z ∈ run s (L ++ (K ++ [(x,y)]))) :
    z ∉ run s (L ++ K) ∧ x*y = z ∧ canMake (run s (L ++ K)) z ∧
    ¬blockedBy P (run s (L ++ K)) z := by
  rw [← List.append_assoc] at growth there
  obtain ⟨up,tail⟩ := growth.parts
  obtain ⟨left,right⟩ := up.parts
  have absent : z ∉ run s (L ++ K) := by
    intro yes
    rw [Composite.append] at yes
    obtain ⟨A,add,short,no,can⟩ :=
      untilMade (fun h => missing (endSub _ _ h)) right yes
    have joint := left.app add
    have bound : n ≤ (L ++ A).length+2 := by
      apply first
      refine (afterGrowth sub joint le_rfl ?_ ?_ ?_).weak
      · rw [Composite.append];exact no
      · rw [Composite.append];exact can
      rw [Composite.append]
      exact fun h => openHere (h.prior (sizeOf add).2)
    simp only [List.length_append,List.length_cons,List.length_nil] at timing bound
    omega
  obtain ⟨on,fresh,_⟩ := tail
  rw [Composite.append,run,run,inserted on fresh] at there
  have eq : x*y = z := ((mem_insert.mp there).resolve_right absent).symm
  refine ⟨absent,eq,eq ▸ byThis on,?_⟩
  rw [Composite.append]
  exact fun h => openHere (h.prior (sizeOf right).2)

def readyAt (P s : State G) (z : G) (n : ℕ) (K : Script G) :=
  adding s K ∧ K.length+2 = n ∧ z ∉ run s K ∧
    canMake (run s K) z ∧ ¬blockedBy P (run s K) z

theorem actualPreparation (sub : P ⊆ s) (out : z ∉ s) (first : firstEnough P s z n)
    (l : fulfills P s z n p) (r : fulfills P (insert z s) z n p) :
    ∃ A B : Script G, ∃ i j x y,
      path s n p = A ++ (i,j)::(B ++ [(x,y)]) ∧ ¬enabled (run s A) i j ∧
      readyAt P s z n (A ++ B) ∧ finish s n p = insert z (run s (A ++ B)) := by
  obtain ⟨A,C,i,j,trace,off,_,len,no,ask,add⟩ := oneMiss sub out first l r
  have eq : finish s n p = run s (A ++ C) := by
    rw [finish,trace,Composite.append,run,show step (run s A) i j = run s A from if_neg off,
      ← Composite.append]
  have end' : z ∈ run s (A ++ C) := eq ▸ l.1
  induction C using List.reverseRecOn with
  | nil =>
    rw [List.append_nil] at end'
    exact (no (endSub _ _ end')).elim
  | append_singleton B c _ =>
    obtain ⟨x,y⟩ := c
    obtain ⟨gone,prod,can,safe⟩ := lastIsTarget sub first len no ask add end'
    rw [← List.append_assoc] at add eq
    obtain ⟨growth,here,fresh,_⟩ := add.parts
    refine ⟨A,B,i,j,x,y,trace,off,⟨growth,?_,gone,can,safe⟩,?_⟩
    · simp only [List.length_append,List.length_cons,List.length_nil] at len ⊢
      omega
    rw [eq,Composite.append,run,run,inserted here fresh,prod]

end JointDecision.Attempts.Futures
