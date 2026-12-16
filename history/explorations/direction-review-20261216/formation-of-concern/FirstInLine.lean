import AReasonToWait

/- One fixed time-independent queue. Taking x (false) is costly,
    taking y (true) is beneficial, relative to idle. Every use of
    the second item is physically downstream of the first. -/
set_option autoImplicit false
namespace OrbitAudit.Stock.Dates.Clock.Line
open Timing

def score (a b : Nat) : Option Bool → Nat
  | none => b
  | some false => 0
  | some true => a+b

def endWithY (n : Nat) : Plan Bool := some true::List.replicate n none

def both (n : Nat) : Plan Bool := some false::endWithY n

abbrev start (p : Plan Bool) := legal (queue Bool) [false,true] [] p
abbrev last (p : Plan Bool) := legal (queue Bool) [true] [false] p

variable {d : Nat → Nat} {a b : Nat} {p : Plan Bool}

theorem legalBoth (n : Nat) : start (both n) := by
  refine legal_cons.mpr ⟨?_,legal_cons.mpr ⟨?_,idle _ _ _ _⟩⟩ <;>
    simp [Inquiry.free,available,queue]

theorem emptyQueue {used : List Bool} (ok : legal (queue Bool) [] used p) :
    p = List.replicate p.length none := by
  induction p with
  | nil => rfl
  | cons z p ih =>
    obtain ⟨can,tail⟩ := legal_cons.mp ok
    cases z with
    | none => exact congrArg (List.cons _) (ih tail)
    | some x => exact False.elim (by have := can x rfl; contradiction)

theorem lastGain (d : Nat → Nat) (a b n : Nat) :
    gain d (score a b) (endWithY n) = (d (n+1) : Int)*a := by
  rw [endWithY,gain,zero,List.length_replicate]
  simp [score]

theorem pairGain (d : Nat → Nat) (a b n : Nat) :
    gain d (score a b) (both n) =
      (d (n+1) : Int)*a - (d (n+2) : Int)*b := by
  rw [both,gain,lastGain,endWithY,List.length_cons,List.length_replicate,score]
  simp only [score,Int.natCast_zero,Int.zero_add,Int.mul_neg,Int.sub_eq_add_neg]
  exact Int.add_comm _ _

theorem lastBest (early : earlierBetter d) (pos : 0 < a) (b n : Nat)
    (len : p.length = n+1) (ok : last p) :
    p = endWithY n ∨ gain d (score a b) p < gain d (score a b) (endWithY n) := by
  induction n generalizing p <;>
    cases p with
    | nil => contradiction
    | cons z p =>
      have same := Nat.succ.inj len
      obtain ⟨can,tail⟩ := legal_cons.mp ok
      cases z with
      | some x =>
        have eq : x = true := by simpa [Inquiry.free,queue] using can x rfl
        subst x
        left
        have done := emptyQueue tail
        rw [same] at done
        exact congrArg (List.cons _) done
      | none =>
        right
        rw [gain,Int.sub_self,Int.mul_zero,Int.zero_add,lastGain]
        first
        | have eq := List.eq_nil_of_length_eq_zero same
          subst p
          have : 0 < (d 1 : Int)*a := Int.mul_pos
            (Int.ofNat_lt.mpr (positive early (by decide))) (by omega)
          exact this
        | rename_i n ih
          have step : (d (n+1) : Int)*a < (d (n+2) : Int)*a :=
            Int.mul_lt_mul_of_pos_right (Int.ofNat_lt.mpr (early _)) (by omega)
          rcases ih same tail with e | h
          · rw [e,lastGain]; exact step
          · rw [lastGain] at h; exact Int.lt_trans h step

theorem takeNow (early : earlierBetter d) (pos : 0 < a) (b n : Nat)
    (len : p.length = n+1) (ok : start (some false::p)) :
    some false::p = both n ∨
      gain d (score a b) (some false::p) < gain d (score a b) (both n) := by
  rcases lastBest early pos b n len (legal_cons.mp ok).2 with e | h
  · exact Or.inl (congrArg (List.cons _) e)
  right
  rw [gain,both,gain,endWithY,List.length_cons,List.length_replicate,len]
  exact Int.add_lt_add_left h _

theorem worth (d : Nat → Nat) (a b n : Nat) (good : 0 < gain d (score a b) (both n)) :
    viable d (score a b) (both n) := by
  have noLoss : viable d (score a b) (List.replicate n none) := by
    clear good
    induction n with
    | zero => exact trivial
    | succ n ih =>
      rw [List.replicate_succ,viable]
      exact ⟨Int.le_of_eq (zero d (score a b) (n+1)).symm,ih⟩
  have last' : 0 ≤ gain d (score a b) (endWithY n) := by
    rw [lastGain]
    exact Int.mul_nonneg (by omega) (by omega)
  exact ⟨Int.le_of_lt good,last',noLoss⟩

#print axioms takeNow
#print axioms worth
end OrbitAudit.Stock.Dates.Clock.Line
