import AnIdleSlot
import WhenTied
import StillWhileWaiting

/- A falsifiable consequence of deliberate delay for an entire remaining
    plan. If every remaining choice can be stopped, an observed profitable
    delay must open a route that is impossible one date earlier. -/
set_option autoImplicit false
namespace OrbitAudit.Stock.Dates.Clock
open Inquiry Timing

variable {X W : Type} {d : Nat → Nat} {u : Option X → Nat} {p : Plan X}

/-- Keep any prefix and decline thereafter. No assumption on which
    other actions would still be offered. -/
def mayStop (can : Plan X → Prop) (p : Plan X) :=
  ∀ a b : Plan X, p = a ++ b → can (a ++ List.replicate b.length none)

def maximal (can : Plan X → Prop) (d : Nat → Nat) (u : Option X → Nat) (p : Plan X) :=
  ∀ q : Plan X, q.length = p.length → can q → total d u q ≤ total d u p

theorem suffixes {can : Plan X → Prop} (stop : mayStop can p)
    (opt : maximal can d u p) : viable d u p := by
  induction p generalizing can with
  | nil => exact trivial
  | cons a p ih =>
    rw [viable]
    let wait := List.replicate (p.length + 1) (none : Option X)
    have yes : can wait := stop [] (a::p) rfl
    have len : wait.length = (a::p).length := List.length_replicate
    have high := opt wait len yes
    have level : 0 ≤ gain d u (a::p) := by
      have eq : gain d u wait = 0 := zero d u _
      rw [accounting,len] at eq
      rw [accounting]; omega
    refine ⟨level,ih (can := fun q => can (a::q)) ?_ ?_⟩
    · intro pre post eq
      exact stop (a::pre) post (by rw [eq]; rfl)
    · intro q same h
      have better := opt (a::q) (by rw [List.length_cons,List.length_cons,same]) h
      rw [total,total,same] at better
      omega

/-- This version allows repeated actions and hidden mechanisms. It has
    no dependence on the one-use stock. Only the idle advance is tested. -/
theorem waitingOpened {can : Plan X → Prop} (early : earlierBetter d)
    (curve : through d (p.length+1))
    (stop : mayStop can (none::p)) (opt : maximal can d u (none::p))
    (worth : 0 < gain d u (none::p)) : ¬can (p ++ [none]) := by
  intro yes
  have v := suffixes stop opt
  rw [viable] at v
  rw [gain,Int.sub_self,Int.mul_zero,Int.zero_add] at worth
  have better := advanceGains early v.2 curve worth
  have len : (p ++ [none]).length = (none::p).length := by simp
  exact Nat.not_le_of_gt ((better_iff d u len.symm).mpr better) (opt _ len yes)

/-- The complete gain can be positive and advancing the plan still make
    it worse, if the last loss was compulsory. -/
def exampleU : Option Bool → Nat
  | none => 5
  | some false => 8
  | some true => 0

theorem forcedLoss :
    gain id exampleU [none,some false,some true] = 1 ∧
    gain id exampleU [some false,some true,none] = -1 ∧
    gain id exampleU [some true] = -5 := by decide

variable [DecidableEq X] {t : Test W X} {s : W} {used : List X}

theorem stopAt (h : legal t s used p) : mayStop (legal t s used) p := by
  intro a b e
  subst p
  induction a generalizing s used with
  | nil => exact idle _ _ _ _
  | cons z a ih =>
    rw [List.cons_append,legal_cons] at h ⊢
    exact ⟨h.1,ih h.2⟩

theorem weaker (top : firstPlace d u t s used p) : amongBest d u t s used p := by
  intro q len ok
  by_cases e : q = p
  · exact Nat.le_of_eq (congrArg (total d u) e)
  exact Nat.le_of_lt (top q len ok e)

theorem nonidleGain (top : firstPlace d u t s used p)
    (active : p ≠ List.replicate p.length none) : 0 < gain d u p := by
  have gt := top _ List.length_replicate (idle _ _ _ _) (Ne.symm active)
  have high := (better_iff d u List.length_replicate).mp gt
  rwa [zero] at high

theorem finish (ok : legal t s used p) : legal t s used (p ++ [none]) := by
  induction p generalizing s used with
  | nil => exact idle _ _ _ 1
  | cons a p ih =>
    rw [legal_cons] at ok
    rw [List.cons_append,legal_cons]
    exact ⟨ok.1,ih ok.2⟩

/-- A first missed, still unspent item on the shifted route. Does not
    require that the first item itself was already available. -/
theorem necessaryOpening (early : earlierBetter d) (curve : through d (p.length+1))
    (ok : legal t s used (none::p)) (top : amongBest d u t s used (none::p))
    (worth : 0 < gain d u (none::p)) :
    ∃ y, some y ∈ p ∧ firstMiss t y s used p := by
  have tail := (legal_cons.mp ok).2
  have fresh := lawful tail
  have clean' : ∀ y ∈ used, some y ∉ p :=
    fun _ h => avoidSpent tail _ (List.mem_append.mpr (.inr h))
  exact findLoss fresh clean' (fun h =>
    waitingOpened early curve (stopAt ok) top worth (finish h))

theorem cannotDelay (early : earlierBetter d) (curve : through d (p.length+1))
    (fixed : still t) (ok : legal t s used (none::p))
    (top : firstPlace d u t s used (none::p)) :
    p = List.replicate p.length none := by
  by_cases e : p = List.replicate p.length none
  · exact e
  have active : none::p ≠ List.replicate (none::p).length none := by
    rw [List.length_cons,List.replicate_succ]; exact fun h => e (List.cons.inj h).2
  obtain ⟨y,_,bad⟩ := necessaryOpening early curve ok (weaker top) (nonidleGain top active)
  exact False.elim (bad.impossible ((skipWait fixed _ _ _).mp ok))

#print axioms waitingOpened
#print axioms necessaryOpening
#print axioms cannotDelay
end OrbitAudit.Stock.Dates.Clock
