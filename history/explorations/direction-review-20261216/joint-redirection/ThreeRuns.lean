import BeforePulse

/-!
Compare a run with an input to two runs without it. At every still
effective site, at least one comparison agrees. Different sites may
match different runs. A light receiver can match one run throughout
its history even when a change reaches it at its very last contact.
-/
set_option autoImplicit false
namespace JointDecision.Raw
open Division
variable {I K : Type} [Fintype K] [DecidableEq I] {s : Stock I K}
  {x v w : Values I} {i j k b : I}

structure Matches (s : Stock I K) (x v w : Values I) : Prop where
  left : equalOnTwo s x v
  right : equalOnTwo s x w
  one : ∀ i, 0 < size s i → x i = v i ∨ x i = w i

theorem Matches.once (h : Matches s x v w) (both : x k = v k ∧ x k = w k) (i j : I) :
    Division.send s x i j k = Division.send s v i j k ∨
    Division.send s x i j k = Division.send s w i j k := by
  by_cases e : k = j
  · subst k
    by_cases g : gain (s i) (s j) = 0
    · exact .inl (by simp [effect,g,both.1])
    rcases h.one i (source g) with l|r
    · exact .inl (by simp [effect,l,both.1])
    · exact .inr (by simp [effect,r,both.2])
  · exact .inl (by simp [effect,e,both.1])

theorem Matches.next (h : Matches s x v w) (thin : small s) (i j : I) :
    Matches (retain s i j) (Division.send s x i j) (Division.send s v i j)
      (Division.send s w i j) := by
  refine ⟨h.left.next thin i j,h.right.next thin i j,fun k alive => ?_⟩
  by_cases big : size s k = 2
  · exact h.once ⟨h.left k big,h.right k big⟩ _ _
  have light : size s k ≤ 1 := by have := thin k;omega
  rcases h.one k (lt_of_lt_of_le alive (decrease thin i j k)) with l|r
  · left
    have := preserved h.left thin light i j alive
    omega
  · right
    have := preserved h.right thin light i j alive
    omega

theorem prependReads (s : Stock I K) (i j : I) (P : Plan I)
    (eq : v b = w b)
    (more : reads (retain s i j) (Division.send s v i j) P b =
      reads (retain s i j) (Division.send s w i j) P b) :
    reads s v ((i,j)::P) b = reads s w ((i,j)::P) b := by
  funext k
  cases k with
  | zero => exact eq
  | succ k => exact congrFun more k

theorem frozen (thin : small s) (empty : size s b = 0) (eq : v b = w b) (P : Plan I) :
    reads s v P b = reads s w P b := by
  funext i
  rw [reads,reads,gone thin empty,gone thin empty,eq]

theorem Matches.watch (h : Matches s x v w) (thin : small s) (light : size s b ≤ 1)
    (both : x b = v b ∧ x b = w b) (L : Plan I) :
    reads s x L b = reads s v L b ∨ reads s x L b = reads s w L b := by
  induction L generalizing s x v w with
  | nil => exact .inl (funext fun i => by simp [reads,play,both.1])
  | cons p L ih =>
    obtain ⟨i,j⟩ := p
    have less := thin.next i j
    by_cases alive : 0 < size (retain s i j) b
    · have l := preserved h.left thin light i j alive
      have r := preserved h.right thin light i j alive
      obtain ⟨xv,xw⟩ := both
      have one := ih (h.next thin i j) less (le_trans (decrease thin i j b) light)
        ⟨by omega,by omega⟩
      exact one.imp (prependReads _ _ _ _ xv) (prependReads _ _ _ _ xw)
    · have off : size (retain s i j) b = 0 := by have := nonneg (retain s i j) b;omega
      rcases h.once both i j with l|r
      · exact .inl (prependReads _ _ _ _ both.1 (frozen less off l L))
      · exact .inr (prependReads _ _ _ _ both.2 (frozen less off r L))

end JointDecision.Raw
