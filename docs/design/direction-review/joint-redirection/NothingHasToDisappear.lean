import AtTheFirstPair

/-! If continuous preservation of the original material is possible,
the same deadline allows a process that never deletes *anything*,
even a new intermediate. Only one hit or miss need affect the choice. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s P : State G}
    {z x y a b : G} {n : ℕ} {p : Plan G} {L : Script G}

def onlyGains (s : State G) : Script G → Prop
  | [] => True
  | (x,y)::L => s ⊆ step s x y ∧ onlyGains (step s x y) L

theorem onlyGains.keeps (h : onlyGains s L) (sub : P ⊆ s) : keptDuring P s L := by
  induction L generalizing s with
  | nil => exact sub
  | cons c L ih =>
    obtain ⟨a,b⟩ := c
    have inc := sub.trans h.1
    exact ⟨sub,ih h.2 inc⟩

/-- The first phase ignores the answer. The single branching question
is followed by no action on a hit, and one production on a miss. -/
def after : Script G → Plan G → Plan G
  | [], p => p
  | (x,y)::L, p => .ask x y (after L p) (after L p)

def rises (s : State G) (z : G) (n : ℕ) (p : Plan G) :=
  z ∈ finish s n p ∧ onlyGains s (path s n p)

theorem startsWith (h : adding s L) (b : L.length ≤ n)
    (rise : rises (run s L) z (n - L.length) p) : rises s z n (after L p) := by
  induction L generalizing n s with
  | nil => exact rise
  | cons c L ih =>
    obtain ⟨x,y⟩ := c
    obtain ⟨on,fresh,more⟩ := h
    rw [List.length_cons] at b
    cases n with
    | zero => omega
    | succ n =>
      rw [run,inserted on fresh,List.length_cons,Nat.add_sub_add_right] at rise
      have rest := ih more (by omega : L.length ≤ n) rise
      unfold rises finish
      rw [after,path,ite_self,run,onlyGains,inserted on fresh]
      exact ⟨rest.1,subset_insert ..,rest.2⟩

def tryOnce (x y a b : G) : Plan G := .ask x y .stop (fixed [(a,b)])

theorem givenAPair (time : 2 ≤ n) (out : z ∉ s) (make : canMake s z)
    (notFull : ¬blockedBy s s z) : ∃ x y a b,
    rises s z n (tryOnce x y a b) ∧ rises (insert z s) z n (tryOnce x y a b) := by
  obtain ⟨x,y,off,on,new⟩ := usefulPair out notFull
  obtain ⟨a,ha,b,hb,act,prod⟩ := make
  have fresh : x*y ∉ insert z s :=
    fun m => new ((mem_insert.mp m).resolve_left (by
      intro e
      rcases mem_insert.mp on.1 with rfl|left
      · exact (different on.2.2).1 e.symm
      have h := (mem_insert.mp on.2.1).resolve_right fun r => off ⟨left,r,on.2.2⟩
      exact (different on.2.2).2 (h.trans e.symm)))
  have yes : enabled s a b := ⟨ha,hb,act⟩
  have add : step s a b = insert z s := by
    rw [inserted yes (fun m => out (prod ▸ m)),prod]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' time
  refine ⟨x,y,a,b,?_,?_⟩ <;> unfold rises finish tryOnce
  · rw [path,if_neg off,fixedPath _ _ _ (by simp),run,run,run,onlyGains,
        show step s x y = s from if_neg off,onlyGains,add]
    exact ⟨mem_insert_self ..,Subset.rfl,subset_insert ..,trivial⟩
  rw [path,if_pos on,path,run,run,onlyGains,inserted on fresh]
  exact ⟨mem_insert_of_mem (mem_insert_self ..),subset_insert ..,trivial⟩

theorem stillAdding (h : adding s L) (out : z ∉ run s L) : adding (insert z s) L := by
  induction L generalizing s with
  | nil => trivial
  | cons c L ih =>
    obtain ⟨a,b⟩ := c
    obtain ⟨on,fresh,more⟩ := h
    rw [run,inserted on fresh] at out
    have ne : a*b ≠ z := fun e => out ((sizeOf more).2 (mem_insert.mpr (.inl e.symm)))
    refine ⟨enabledMore (subset_insert ..) on,by simp [ne,fresh],?_⟩
    rw [insert_comm];exact ih more out

theorem withoutAnyLoss (out : z ∉ s) :
    possibleWhile s s z n ↔ ∃ K x y a b, adding s K ∧ K.length + 2 ≤ n ∧
      rises s z n (after K (tryOnce x y a b)) ∧
      rises (insert z s) z n (after K (tryOnce x y a b)) := by
  constructor
  · intro ok
    obtain ⟨K,h,time,no,m,open'⟩ := freshQuestion out ok
    obtain ⟨x,y,a,b,l,r⟩ := givenAPair (by omega : 2 ≤ n - K.length) no m open'
    have same := unchanged h no
    have add := stillAdding h no
    refine ⟨K,x,y,a,b,h,time,startsWith h (by omega) l,startsWith add (by omega) ?_⟩
    rw [same];exact r
  rintro ⟨K,x,y,a,b,h,k,l,r⟩
  exact ⟨_,⟨l.1,l.2.keeps (Subset.refl _)⟩,⟨r.1,r.2.keeps (subset_insert ..)⟩⟩

end JointDecision.Attempts.Futures
