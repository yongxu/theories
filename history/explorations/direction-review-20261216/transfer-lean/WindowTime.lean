import StartCondition
import TurnTiming

/-!
# Necessary bounds on the least feasible deadline

The threshold may already be met (d = 0). Given a valid menu and no
spare round, hit characterizes the existence of a strategy. The remaining
bounds assume feasibility. Sharpness for a constructed batch is in SameBatch.
-/
set_option autoImplicit false
namespace WindowTime

open Concern.Reaction Concern.Reaction.OldUse Concern.Reaction.Window
open FlightUse AssaySize MovingAssay
open ReadAssay (sign signs)
universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w N lag j b : Nat} {h : Memory S} {s : State S}
  {r t q : Round edge x y} {f g : Split x y} {R : Round edge x y → Prop}

open AssayScale ReleaseWindow TestHorizon RemainingTests SpareFlight ShortScript LastRead

variable {d : Nat} {p : Menu R}

/-- Starting conditions for reaching the single-query threshold from below or at it.
Starting with a capped history, ReleaseWindow.generated preserves only the cap here. -/
structure Short (x y : S) (N lag w : Nat) (s : State S) (d : Nat) : Prop where
  pos : 0 < w
  lead : (w : Int) ≤ gap x y s.book
  wide : ¬ Narrow w (gap x y s.book)
  above : 0 < level x y w s.book
  cap : capped s.busy
  room : (read x y s.book).r < free N lag s.busy
  need : (free N lag s.busy : Int) + d = cut x y w s.book

theorem fromCounts {i : Nat} (ne : x ≠ y) (init : 3 ≤ i)
    (cap : capped s.busy) (book : s.book = stock x (2*d + 2*i - 1))
    (now : free N lag s.busy = i) : Short x y N lag 3 s d := by
  have n : gap x y s.book = (2*d + 2*i - 1 : Nat) := by
    simp [gap,book,Concern.Reaction.Window.amount ne,diff]
  have r : (read x y s.book).r = 0 := by simp [book,Concern.Reaction.Window.amount ne]
  exact ⟨by decide,by omega,by simp [Narrow],by unfold level; omega,cap,by omega,
    by rw [cut,r,now,level,n]; omega⟩

omit [DecidableEq S] in
theorem cross {i : Nat} {C : Int} (cap : capped s.busy)
    (initial : (free N lag s.busy : Int) ≤ C)
    (reach : C ≤ (free N lag (after s i).busy : Int)) :
    ∃ k, k ≤ i ∧ (free N lag (after s k).busy : Int) = C := by
  induction i with
  | zero => exact ⟨0,Nat.le_refl _,Int.le_antisymm initial reach⟩
  | succ i ih =>
    by_cases prior : C ≤ (free N lag (after s i).busy : Int)
    · obtain ⟨k,h,e⟩ := ih prior
      exact ⟨k,Nat.le.step h,e⟩
    have bound : capped (after s i).busy := by
      intro v a
      simp only [after,List.mem_append,List.mem_replicate] at a
      rcases a with ⟨_,rfl⟩|b
      · decide
      · exact cap _ b
    have limit := speed bound N lag 1
    change free N lag (after s (i+1)).busy ≤ _ at limit
    exact ⟨i+1,Nat.le_refl _,by omega⟩

/-- A first hit of the single-query cut can replace any successful
strategy. Before that hit the trial can still wait without losing the book. -/
theorem hit (m : Valid o life p) (closed : ¬ spare R o life) (z : Short x y N lag w s d) :
    within R N lag o life w s j ↔
    ∃ i, i ≤ lag ∧ i < j ∧ clear x y N lag s i ∧
      (free N lag (after s i).busy : Int) = cut x y w s.book := by
  rw [RemainingTests.exact m.hi m.lo m.both p.i.property p.l.property p.c.property
    z.pos z.lead,strategy]
  constructor
  · rintro ⟨i,clearAll,bound⟩
    have lo : low x y w s.book = cut x y w s.book := if_neg (Int.ne_of_gt z.above)
    have reach : cut x y w s.book ≤ (free N lag (after s i).busy : Int) ∧ i < j := by
      change (1 ≤ j-i ∧ easy x y w s.book (free N lag (after s i).busy)) ∨
        (2 ≤ j-i ∧ (spare R o life ∨ low x y w s.book ≤ (free N lag (after s i).busy : Int)))
        at bound
      simp only [easy,z.wide,lo,closed,false_or] at bound
      omega
    have replace : free N lag (after s (min lag i)).busy = free N lag (after s i).busy := by
      by_cases e : i ≤ lag
      · rw [Nat.min_eq_right e]
      · rw [settled _ _ _ _ (by omega),settled _ _ _ _ (by omega)]
    have now := reach.1
    rw [← replace] at now
    obtain ⟨k,h,e⟩ := cross z.cap (by have := z.need; omega) now
    exact ⟨k,by omega,by omega,fun a ha => clearAll a (by omega),e⟩
  · rintro ⟨i,_,le,ok,e⟩
    exact ⟨i,ok,.inl ⟨by omega,.inr (.inl e)⟩⟩

theorem account (m : Valid o life p) (closed : ¬ spare R o life) (z : Short x y N lag w s d)
    (yes : within R N lag o life w s j) :
    ∃ i, d ≤ i ∧ i < j ∧ i ≤ lag ∧
      load lag s.busy = i + d + load (lag-i) s.busy ∧ within R N lag o life w s (i+1) := by
  obtain ⟨i,before,le,ok,e⟩ := (hit m closed z).mp yes
  have a := speed z.cap N lag i
  have need := z.need
  have room := z.room
  refine ⟨i,by omega,le,before,?_,(hit m closed z).mpr ⟨i,before,by omega,ok,e⟩⟩
  rw [free,held,Nat.min_eq_right before] at e
  unfold free at room need
  omega

/-- Here j is the least common deadline for a strategy that works for every split.
A particular run may finish earlier. -/
theorem fixedWindow (m : Valid o life p) (closed : ¬ spare R o life) (z : Short x y N lag w s d)
    (yes : within R N lag o life w s j)
    (least : ∀ k, k < j → ¬ within R N lag o life w s k) :
    d+1 ≤ j ∧ j+d ≤ load lag s.busy + 1 ∧
    j+load lag s.busy ≤ 2*lag+d+1 := by
  obtain ⟨i,lo,le,before,eq,ok⟩ := account m closed z yes
  have bound := dropBound z.cap (lag-i) 0 (Nat.zero_le _)
  have empty : load 0 s.busy = 0 := rfl
  have high := Nat.le_of_not_gt fun h => least _ h ok
  omega

theorem optimal (m : Valid o life p) (closed : ¬ spare R o life) (z : Short x y N lag w s d)
    (yes : within R N lag o life w s j)
    (least : ∀ k, k < j → ¬ within R N lag o life w s k) :
    d+1 ≤ j ∧ j+d ≤ load lag s.busy + 1 := by
  obtain ⟨lo,hi,_⟩ := fixedWindow m closed z yes least
  exact ⟨lo,hi⟩

#print axioms fromCounts
#print axioms cross
#print axioms hit
#print axioms account
#print axioms fixedWindow
#print axioms optimal

end WindowTime
