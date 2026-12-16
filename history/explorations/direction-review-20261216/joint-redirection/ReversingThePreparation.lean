import BeforeAnythingIsCleared
import NothingHasToDisappear

/-! One question and one compensating call can be followed by
the reverse of the preparation. The resulting endpoint is exact
and every protected item was available at all prefixes. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

theorem keptDuring.app (left : keptDuring P s L) (right : keptDuring P (run s L) K) :
    keptDuring P s (L ++ K) := by
  induction L generalizing s with
  | nil => exact right
  | cons c L ih =>
    obtain ⟨x,y⟩ := c
    exact ⟨left.1,ih left.2 right⟩

theorem keptDuring.backwards (h : keptDuring P s L) :
    keptDuring P (run s L) L.reverse := by
  induction L generalizing s with
  | nil => exact h
  | cons c L ih =>
    obtain ⟨x,y⟩ := c
    rw [run,List.reverse_cons]
    apply (ih h.2).app
    rw [rewind,keptDuring,Composite.undo]
    exact ⟨h.2.initial,h.1⟩

theorem afterPath (L : Script G) (t : State G) (p : Plan G) (time : L.length ≤ n) :
    path t n (after L p) = L ++ path (run t L) (n-L.length) p := by
  induction L generalizing t n with
  | nil => rfl
  | cons c L ih =>
    obtain ⟨x,y⟩ := c
    cases n with
    | zero => simp at time
    | succ n =>
      rw [after,path,ite_self,run,List.cons_append,List.length_cons,Nat.add_sub_add_right]
      rw [List.length_cons] at time
      rw [ih _ (by omega)]

def askThenUndo (x y a b : G) (L : Script G) :=
  after L (.ask x y (fixed ((x,y)::L.reverse)) (fixed ((a,b)::L.reverse)))

theorem clearAfter (sub : P ⊆ s) (h : adding s L) (out : z ∉ run s L)
    (openNow : ¬blockedBy P (run s L) z) (make : canMake (run s L) z)
    (time : 2*L.length+2 ≤ n) : cleanArrival P s z n := by
  obtain ⟨x,y,off,on,safe⟩ := usefulPair out openNow
  obtain ⟨a,ha,b,hb,act,prod⟩ := make
  have create : step (run s L) a b = insert z (run s L) := by
    rw [inserted (show enabled (run s L) a b from ⟨ha,hb,act⟩)
      (fun m => out (prod ▸ m)),prod]
  have extra := (stillAdding h out).protect (sub.trans (subset_insert z s))
  have clear := extra.backwards
  have orig := sub.trans (sizeOf h).2
  have high := orig.trans (subset_insert z (run s L))
  have eq := unchanged h out
  have returnAll : run (insert z (run s L)) L.reverse = insert z s := by
    rw [← eq,rewind]
  rw [eq] at clear
  let p := askThenUndo x y a b L
  obtain ⟨m,remaining⟩ : ∃ m, n - L.length = m+1 := ⟨n-L.length-1,by omega⟩
  have miss : step (run s L) x y = run s L := if_neg off
  have one : path s n p = L ++ ((x,y)::(a,b)::L.reverse) := by
    unfold p askThenUndo
    rw [afterPath _ _ _ (by omega),remaining,path,if_neg off,
      fixedPath _ _ _ (by rw [List.length_cons,List.length_reverse];omega)]
  have two : path (insert z s) n p = L ++ ((x,y)::(x,y)::L.reverse) := by
    unfold p askThenUndo
    rw [afterPath _ _ _ (by omega),eq,remaining,path,if_pos on,
      fixedPath _ _ _ (by rw [List.length_cons,List.length_reverse];omega)]
  refine ⟨p,?_,?_⟩
  · rw [endsAt,finish,one,Composite.append,run,miss,run,create,returnAll]
    refine ⟨(h.protect sub).app ?_,rfl⟩
    rw [keptDuring,miss,keptDuring,create]
    exact ⟨orig,orig,clear⟩
  rw [endsAt,finish,two,Composite.append,eq,run,run,Composite.undo,returnAll]
  refine ⟨extra.app ?_,rfl⟩
  rw [eq,keptDuring,keptDuring,Composite.undo]
  exact ⟨high,fun v hv => (notChanged _ (show v ≠ x*y from fun e => safe (e ▸ hv))).mpr
    (high hv),clear⟩

end JointDecision.Attempts.Futures
