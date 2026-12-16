import MakingAnotherWay

/-! Continuous absence of visible change. The query set is recomputed
from the live births after each actual step. If the answers agree,
the sites queried also agree. No assumption of a fixed graph. -/
namespace Composite.Ties.Return.Interval
open Finset
variable {H : Type*} [Group H] [DecidableEq H]
  {s t : Scene H} {f g : Call H} {n i : Nat}

theorem nearer (a : Made s) (h : enabled s.here f.1 f.2) (b : i ≤ n) :
    reach s f i ⊆ reach s f n := by
  induction b with
  | refl => exact Subset.rfl
  | step _ ih => exact Subset.trans ih (reach_grows a h _)

theorem inside_again (s : Scene H) {m u : State H} (b : u ⊆ m) :
    view (asScene (net (view (asScene (net s)) m))) u = view (asScene (net s)) u := by
  have c (x : H) (v : x ∈ u) := b v
  rw [scene_eq]
  refine ⟨?_,?_,rfl,rfl,rfl⟩ <;> ext x <;>
    simp only [view,asScene,net,bare,mem_inter,mem_filter] <;> grind

theorem reread (a : Made s) (h : enabled s.here f.1 f.2) (b : i ≤ n) :
    reach (atRange s f n) f i = reach s f i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have y := Nat.le_of_succ_le b
    rw [reach_more,reach_more,atRange,ih y]
    exact congrArg names (inside_again _ (nearer a h y))

theorem same_actors (a : Made s) (b : Made t) (h : enabled s.here f.1 f.2)
    (d : atRange t f n = atRange s f n) : enabled t.here f.1 f.2 := by
  have p : pair f ⊆ t.here := by
    have x : pair f ⊆ reach s f (n+1) := nearer a h (Nat.zero_le _)
    rw [reach_more,← d] at x
    exact Subset.trans x (inside b.plain _)
  exact ⟨p (mem_insert_self ..),p (mem_insert_of_mem (mem_singleton_self ..)),h.2.2⟩

theorem same_range (a : Made s) (b : Made t) (h : enabled s.here f.1 f.2)
    (d : atRange t f n = atRange s f n) : reach t f n = reach s f n := by
  rw [← reread b (same_actors a b h d) (le_refl n),d,reread a h (le_refl n)]

theorem unseen_fresh (a : Made s) (h : enabled s.here f.1 f.2)
    (u : enabled s.here g.1 g.2) (v : child g ∉ s.here) :
    atRange (act s g) f n = atRange s f n ↔ ¬ among g (reach s f n) := by
  constructor
  · intro d m
    have z := (first_seen a h u v n).mpr m
    rw [reach_more,d,← reach_more] at z
    exact v (inside_reach a h _ z)
  · intro m
    rw [act,if_pos u,if_neg v]
    exact (same_below a h v m).2

def Unnoticed (f : Call H) (n : Nat) (s : Scene H) : Script H → Prop
  | [] => True
  | g::l => atRange (act s g) f n = atRange s f n ∧ Unnoticed f n (act s g) l

theorem Unnoticed.finish {l : Script H} (u : Unnoticed f n s l) :
    atRange (sceneAfter s l) f n = atRange s f n := by
  induction l generalizing s with
  | nil => rfl
  | cons g l ih => exact (ih u.2).trans u.1

theorem Unnoticed.append {l r : Script H} (u : Unnoticed f n s l)
    (v : Unnoticed f n (sceneAfter s l) r) : Unnoticed f n s (l ++ r) := by
  induction l generalizing s with
  | nil => exact v
  | cons g l ih => exact ⟨u.1,ih u.2 v⟩

end Composite.Ties.Return.Interval
