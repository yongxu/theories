import AReasonToWait

/- Check what is lost if a recorded item cannot be valued below idle.
   Do not assume the same of an unobserved item unless explicitly stated. -/
set_option autoImplicit false
namespace OrbitAudit.Stock.Dates.Clock
open Inquiry Timing

variable {W X : Type} {u : Option X → Nat} {d : Nat → Nat} {p : Plan X}

theorem shiftNoLoss (early : earlierBetter d) (ok : ∀ a ∈ p, u none ≤ u a) :
    gain d u p ≤ gain (sooner d) u p ∧ (0 < gain d u p → gain d u p < gain (sooner d) u p) := by
  induction p with
  | nil =>
    simp [gain]
  | cons a p ih =>
    have self : 0 ≤ (u a : Int) - u none := by have := ok a (by simp); omega
    have next := fun z hz => ok z (List.mem_cons_of_mem _ hz)
    have ⟨weak,strong⟩ := ih next
    have time : (d (p.length+1) : Int) < (sooner d (p.length+1) : Int) :=
      Int.ofNat_lt.mpr (early _)
    rw [gain,gain]
    refine ⟨Int.add_le_add (Int.mul_le_mul_of_nonneg_right (Int.le_of_lt time) self) weak,?_⟩
    intro pos
    by_cases eq : (u a : Int) - u none = 0
    · rw [eq,Int.mul_zero,Int.zero_add] at pos ⊢
      rw [Int.mul_zero,Int.zero_add]
      exact strong pos
    exact Int.add_lt_add_of_lt_of_le (Int.mul_lt_mul_of_pos_right time (by omega)) weak

/-- One may use the actual route alone for the sign premise. It need
    not constrain any item outside it. No curvature or right to stop. -/
theorem noLossOpening {can : Plan X → Prop} (early : earlierBetter d)
    (sign : ∀ a ∈ p, u none ≤ u a) (opt : maximal can d u (none::p))
    (worth : 0 < gain d u (none::p)) : ¬ can (p ++ [none]) := by
  intro possible
  have len : (p ++ [none]).length = (none::p).length := by simp
  have le := opt _ len possible
  apply Nat.not_le_of_gt _ le
  apply (better_iff d u len.symm).mpr
  rw [gain,Int.sub_self,Int.mul_zero,Int.zero_add] at worth ⊢
  rw [shift]
  exact (shiftNoLoss early sign).2 worth

end OrbitAudit.Stock.Dates.Clock

namespace OrbitAudit.Stock.Dates.Timing
open Inquiry

variable {W X : Type} [DecidableEq X] {t : Test W X} {s : W} {x y z : X} {d : Nat → Nat}

def freeGoods (u : Option X → Nat) := ∀ a, u none ≤ u a

theorem noShorter (early : earlierBetter d) {u : Option X → Nat}
    (sign : u none ≤ u (some x)) (sign' : u none ≤ u (some y))
    (top : wins d u t s (target x y)) :
    ¬ can t s (bothEarly x y) ∧ ¬ can t s (moved x y) := by
  have high := swap_mul (Nat.le_of_lt (early 2)) sign
  have low := swap_mul (Nat.le_of_lt (early 1)) sign'
  simp only [Nat.reduceAdd] at high low
  constructor
  · intro yes
    have := top (bothEarly x y) rfl yes (by simp [target,bothEarly])
    simp only [total,List.length_cons,List.length_nil,Nat.reduceAdd] at this
    omega
  · intro yes
    have := top (moved x y) rfl yes (by simp [target,moved])
    simp only [total,List.length_cons,List.length_nil,Nat.reduceAdd] at this
    omega

/-- The two-object experiment. Even if all scores apart from idle
    must be strictly positive, 0,1,d 3+1 work whenever each version
    of gaining y after taking x on the first day is impossible. -/
theorem withTwo (early : earlierBetter d) (h : Observation t s x y)
    (only : ∀ q : Plan X, q.length = 3 → can t s q → drawsFrom q (target x y)) :
    (∃ u, freeGoods u ∧ wins d u t s (target x y)) ↔
      ¬ can t s (bothEarly x y) ∧ ¬ can t s (moved x y) := by
  constructor
  · rintro ⟨u,ok,top⟩
    exact noShorter early (ok _) (ok _) top
  · rintro ⟨e,m⟩
    refine ⟨award x 0 1 (d 3+1), fun _ => Nat.zero_le _,?_⟩
    have pos : 0 < d 1 := Clock.positive early (by decide)
    have hi : d 3+1 ≤ d 1*(d 3+1) := Nat.le_mul_of_pos_left _ pos
    intro q len ok diff
    apply insideWins h _ q len ok diff (only q len ok)
    have step : d 1 < d 2 := early 1
    have more : d 2 < d 3 := early 2
    simp only [ahead,Nat.mul_zero,Nat.mul_one]
    exact ⟨by omega,by omega,by omega,fun r => (e r).elim,fun r => (m r).elim,
      fun _ => by omega,fun _ => by omega⟩

theorem unobserved {u : Option X → Nat} (early : earlierBetter d) (sign : freeGoods u)
    (route : can t s [some x,some z,some y]) :
    ¬ wins d u t s (target x y) := by
  intro top
  have high := swap_mul (Nat.le_of_lt (early 2)) (sign (some x))
  have free := Nat.mul_le_mul_left (d 2) (sign (some z))
  have better := top [some x,some z,some y] rfl route (by simp [target])
  simp only [Nat.reduceAdd] at high
  simp only [total,List.length_cons,List.length_nil,Nat.reduceAdd] at better
  omega

#print axioms withTwo
#print axioms unobserved
end OrbitAudit.Stock.Dates.Timing
