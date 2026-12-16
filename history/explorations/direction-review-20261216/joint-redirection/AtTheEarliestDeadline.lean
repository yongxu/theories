import HowMuchMayRemain

/-! At the least deadline, on the history initially without z,
every successful policy really has a single miss. Every other
attempt creates a new item which remains to the end. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

theorem runSize (s : State G) (L : Script G) : (run s L).card ≤ s.card+L.length := by
  have a := changes s L
  have b := card_le_card (endSub s L)
  omega

theorem allAdded (full : (run s L).card = s.card+L.length) : adding s L := by
  induction L generalizing s with
  | nil => trivial
  | cons pair L ih =>
    obtain ⟨a,b⟩ := pair
    rw [run,List.length_cons] at full
    have bound := runSize (step s a b) L
    have more : ¬step s a b ⊆ s := fun sub => by
      have size := card_le_card sub;omega
    have on : enabled s a b := Classical.byContradiction fun off =>
      more (by rw [step,if_neg off])
    have new : a*b ∉ s := fun h => more (by
      rw [step,if_pos on,Composite.flip,if_pos h];exact erase_subset ..)
    rw [inserted on new] at full
    exact ⟨on,new,ih (by rw [card_insert_of_notMem new];omega)⟩

theorem allSeen (full : (seen s L).card = s.card+L.length) : adding s L := by
  have a := changes s L
  have b := runSize s L
  exact allAdded (by omega)

def firstEnough (P s : State G) (z : G) (n : ℕ) :=
  ∀ k, possibleWhile P s z k → n ≤ k

theorem cannotShorten (sub : P ⊆ s) (out : z ∉ s) (first : firstEnough P s z n)
    (no : z ∉ seen s L) (ask : ¬blockedBy P (run s L) z)
    (done : z ∈ run s (L ++ K)) : s.card+n ≤ (seen s (L ++ K)).card+1 := by
  obtain ⟨A,grow,eq,size⟩ := harvestSize s (L ++ K)
  have final := endSub s (L ++ K) done
  have min : n ≤ A.length+1 := by
    apply first
    apply (bothNeeded sub out).mpr
    constructor
    · exact ⟨A,Nat.lt_succ_self _,singleton_subset_iff.mpr (eq.symm ▸ final)⟩
    obtain ⟨B,h,e,k⟩ := harvestSize s L
    have less := card_lt_card (show seen s L ⊂ seen s (L++K) from
      ⟨sawPrefix ..,fun sub => no (sub final)⟩)
    refine ⟨B,by omega,?_,?_⟩
    · rw [addingSeen h,e];exact no
    rw [addingSeen h,e]
    exact fun all => ask (fun a ha => all _ (endSub _ _ ha))
  omega

theorem oneMiss (sub : P ⊆ s) (out : z ∉ s) (first : firstEnough P s z n)
    (l : fulfills P s z n p) (r : fulfills P (insert z s) z n p) :
    ∃ A B : Script G, ∃ x y,
      path s n p = A ++ (x,y)::B ∧ ¬enabled (run s A) x y ∧
      enabled (insert z (run s A)) x y ∧ (A ++ B).length + 1 = n ∧
      z ∉ seen s A ∧ ¬blockedBy P (run s A) z ∧ adding s (A ++ B) := by
  obtain ⟨A,B,k,no,ask,done,trace⟩ := skipMiss (P := P) (n := n) (p := p)
    (allowed := fun v => z ∈ v) out (fun _ h => h) ⟨l.2,l.1⟩ ⟨r.2,r.1⟩
  have min := cannotShorten sub out first no ask done
  have bound := changes s (A ++ B)
  have max := runSize s (A ++ B)
  have len : (A ++ B).length+1 = n := by omega
  obtain ⟨x,y,call,off,on⟩ := trace len
  exact ⟨A,B,x,y,call,off,on,len,no,ask,allSeen (by omega)⟩

theorem simultaneousGrowth (sub : P ⊆ s) (out : z ∉ s) (first : firstEnough P s z n)
    (l : fulfills P s z n p) (r : fulfills P (insert z s) z n p) :
    s ⊆ finish s n p ∧ (finish s n p).card + 1 = s.card + n := by
  obtain ⟨A,B,x,y,e,off,_,len,_,_,add⟩ := oneMiss sub out first l r
  rw [finish,e,Composite.append,run,show step (run s A) x y = run s A from if_neg off,
    ← Composite.append]
  exact ⟨(sizeOf add).2,by rw [(sizeOf add).1];omega⟩

end JointDecision.Attempts.Futures
