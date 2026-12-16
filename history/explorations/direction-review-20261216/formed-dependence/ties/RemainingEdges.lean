import AfterAnOpening

/-! The no-interference claim is a fact about the subsequent births.
It holds for arbitrary extra old cut records, which are changed only
by the three actual births. It is not a claim that every such history
was reached, or that sensing is unaffected before the first step. -/
namespace Composite.Ties
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}

def extra (s : Scene H) (c : Marks H) := {s with cuts := c}

theorem fresh_step (c : Marks H) (h : enabled s.here e.1 e.2)
    (k : child e ∉ s.here) :
    act (extra s c) e = extra (act s e) (c.erase e) ∧ Visible (extra s c) e := by
  refine ⟨?_,fun _ a => (k a).elim⟩
  unfold act
  simp only [extra,if_pos h,if_neg k]
  rfl

end Composite.Ties

namespace Composite.Possibility.Four.Echo.Linked
open Composite.Ties Finset

def leftover (d : Bool) (c : Marks G) :=
  ((c.erase (firstPair d)).erase (U,K)).erase (T,U)

theorem two_arms (d : Bool) (u : Marks G) :
    Ends true (extra (forked d) u) 2 (extra (result d) ((u.erase (U,K)).erase (T,U))) := by
  have g {s t : Site} {e : Call G}
      (h : enabled s.here e.1 e.2 ∧ child e ∉ s.here ∧ Ties.act s e = t) (b : Marks G) :
      Ties.act (extra s b) e = extra t (b.erase e) ∧ Visible (extra s b) e := by
    rw [← h.2.2]
    exact fresh_step b h.1 h.2.1
  have a : Ends true (extra (result d) ((u.erase (U,K)).erase (T,U))) 0
      (extra (result d) ((u.erase (U,K)).erase (T,U))) := finish rfl
  have k : options (extra (forked d) u) = {(T,U),(U,K)} := (new_pair d).2.2.1
  apply branch (by rw [k]; exact insert_nonempty ..)
  intro e h
  rw [k,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl
  · obtain ⟨b,p⟩ := g (s := forked d) (e := (T,U)) (t := madeV d)
      (by cases d <;> simp only [scene_eq] <;> decide) u
    refine ⟨fun _ => p,?_⟩
    rw [b]
    obtain ⟨y,m⟩ := g (s := madeV d) (e := (U,K)) (t := result d)
      (by cases d <;> simp only [scene_eq] <;> decide) (u.erase (T,U))
    rw [erase_right_comm (a := (T,U)) (b := (U,K))] at y
    exact Ties.only (s := extra (madeV d) (u.erase (T,U)))
      (show options (madeV d) = {(U,K)} by cases d <;> decide) y (fun _ => m) a
  · obtain ⟨b,p⟩ := g (s := forked d) (e := (U,K)) (t := madeX d)
      (by cases d <;> simp only [scene_eq] <;> decide) u
    refine ⟨fun _ => p,?_⟩
    rw [b]
    obtain ⟨y,m⟩ := g (s := madeX d) (e := (T,U)) (t := result d)
      (by cases d <;> simp only [scene_eq] <;> decide) (u.erase (U,K))
    exact Ties.only (s := extra (madeX d) (u.erase (U,K)))
      (show options (madeX d) = {(T,U)} by cases d <;> decide) y (fun _ => m) a

theorem many_cuts (d : Bool) (c : Marks G) :
    Ends true (extra (absent d) c) 3 (extra (result d) (leftover d c)) := by
  obtain ⟨h,k⟩ : enabled (absent d).here (firstPair d).1 (firstPair d).2 ∧
      child (firstPair d) ∉ (absent d).here := by cases d <;> decide
  obtain ⟨f,v⟩ := fresh_step (s := absent d) (e := firstPair d) c h k
  rw [(new_pair d).2.1] at f
  exact Ties.only (s := extra (absent d) c) (first_chance d).2.2.2.2.2.2.2 f
    (fun _ => v) (two_arms d (c.erase (firstPair d)))

theorem recovered (d : Bool) : Ends true (absent d) 3 (result d) := many_cuts d ∅

theorem too_soon (d : Bool) : Ends false (linked d) 4 (result d) := by
  obtain ⟨_,_,_,a,_,b⟩ := new_pair d
  have k : options (mistaken d) = {firstPair d} := by cases d <;> decide
  have n : ¬(false = true) := by decide
  exact Ties.only (first_chance d).2.2.2.2.2.1 a (fun h => (n h).elim)
    (Ties.only k b (fun h => (n h).elim) (relax (two_arms d ∅)))

/-- This uses the earlier test for the possibility of replacement,
which is weaker than having a present invitation for each replacement. -/
theorem back (d : Bool) {l : Script G} (h : Complete (absent d) l) :
    l.length = 3 ∧ throughLinks (absent d) l = result d ∧
    allBack (run (absent d).here l) ∧ Quiet (result d) := by
  obtain ⟨a,b⟩ := (recovered d).result h
  refine ⟨a,(recovered d).implemented (still_local d).2.2.2 h,?_,rfl⟩
  rw [← Ties.same_matter,b]
  obtain ⟨_,_,_,_,_,_,r,f,_⟩ :=
    back_from_support (traceItem d) (by cases d <;> decide)
  rw [r] at f
  exact f

end Composite.Possibility.Four.Echo.Linked
