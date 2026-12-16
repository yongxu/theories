import ChooseLater

/-! A common call at a full state and the same state with
one additional item changes their containment order only by
toggling that very item. Track how soon feedback can matter. -/
set_option autoImplicit false
namespace JointDecision.Attempts
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t : State G} {z x y : G}

theorem firstSame (sub : s ⊆ t) (tree : Plan G) (live : Live s (path s 2 tree)) :
    path s 2 tree = path t 2 tree := by
  cases tree with
  | stop => rfl
  | ask u v a b =>
    have on : enabled s u v := live.1
    rw [path,path,if_pos on,if_pos (enabledMore sub on),
      noEarlierFeedback (s := step s u v) (t := step t u v) _ (le_refl 1)]

theorem addedBefore (on : enabled s x y) (otherProduct : x*y ≠ z) :
    step s x y ⊆ step (insert z s) x y := by
  rw [step,if_pos on,step,if_pos (enabledMore (subset_insert z s) on)]
  intro r hr
  by_cases same : r = x*y
  · subst r
    rw [target] at hr ⊢
    simp [hr,otherProduct]
  exact (other _ same).mpr (mem_insert_of_mem ((other _ same).mp hr))

/-- If the lists diverge there is a shortcut *from the smaller
stock* to at least one of the two outcomes. -/
theorem threeReplies (out : z ∉ s) (tree : Plan G) :
    path s 3 tree = path (insert z s) 3 tree ∨
    (∃ L : Script G, L.length ≤ 2 ∧ run s L = finish s 3 tree) ∨
    (∃ L : Script G, L.length ≤ 2 ∧ run s L = finish (insert z s) 3 tree) := by
  by_cases live : Live s (path s 3 tree)
  · cases tree with
    | stop => exact .inl rfl
    | ask x y yes no =>
      have on : enabled s x y := live.1
      have also := enabledMore (subset_insert z s) on
      rw [path,if_pos on,Live] at live
      by_cases hit : x*y = z
      · right;right
        refine ⟨path s 2 yes,size ..,?_⟩
        have cameBack : step (insert z s) x y = s := by
          rw [step,if_pos also,hit,Composite.flip,if_pos (mem_insert_self ..),erase_insert out]
        rw [finish,path,if_pos also,run,cameBack]
      left
      rw [path,path,if_pos on,if_pos also,firstSame (addedBefore on hit) yes live.2]
  obtain ⟨L,less,e⟩ := waste live
  exact .inr (.inl ⟨L,Nat.le_of_lt_succ (less.trans_le (size ..)),e⟩)

/-- Two different items cannot both be removed in a single attempt. -/
theorem eachNeedsACall {a b : G} (ne : a ≠ b) (ma : a ∈ s) (mb : b ∈ s)
    (ha : a ∉ t) (hb : b ∉ t) {L : Script G} (e : run s L = t) : 2 ≤ L.length := by
  have back : run t L.reverse = s := by rw [← e,rewind]
  have x := needed (L := L.reverse) ha (by rw [back];exact ma)
  have y := needed (L := L.reverse) hb (by rw [back];exact mb)
  match L with
  | [] => simp [products] at x
  | [c] => simp [products] at x y;exact (ne (x.trans y.symm)).elim
  | _::_::_ => simp

end JointDecision.Attempts
