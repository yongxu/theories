import TurnRecord

/-!
# Two explicitly attainable errors

Both simulators use only A, B, Z, V. At low noise one replacement
moves probability mass in just the P row. At high noise a lottery
between three trees can instead alter only the D row. The desired
recipient gets a two-bit transcript in either case.
-/

namespace Replacement

open LampRecords LampOrder TransferError TurnRecord NoisyTrials DelayDecision
open GapProbe Method Dao.Analysis.Probability ProbeMenu

noncomputable section
variable {q : ℝ}

def simple (b : Bool) : Scheme where
  seeds := Unit
  finite := inferInstance
  coins := diracDist ()
  test := fun _ => plan (A,second b,B)
  allowed := by
    rintro ⟨⟩
    refine ⟨Or.inl rfl,fun x => ?_⟩
    cases b <;> cases x <;> unfold minimal <;> decide
  post := fun _ x => diracDist x

def lottery (h : Rate q) : FinDist (Option Bool) where
  w a := if a.isSome then q else 1-2*q
  nonneg _ := by split <;> linarith [h.1,h.2]
  sumEqOne := by simp [Fintype.sum_option]

def tryPlan (b : Bool) : Option Bool → Plan
  | some false => plan (A,second b,A)
  | some true => plan (A,second b,Z)
  | none => if b then plan (V,A,Z) else plan (B,Z,A)

def lastBit (w : Word) : Word := (w.1,flip w.1 w.2)
def relay (a : Option Bool) (w : Word) : Word :=
  match a with
  | some false => lastBit w
  | some true => w
  | none => if w.2 then (true,true) else (false,w.1)

def mixed (h : Rate q) (b : Bool) : Scheme where
  seeds := Option Bool
  finite := inferInstance
  coins := lottery h
  test := tryPlan b
  allowed := by
    rintro (_|a)
    · refine ⟨?_,fun x => ?_⟩
      · cases b <;> unfold minimal <;> decide
      · cases b <;> cases x <;> unfold minimal <;> decide
    · refine ⟨?_,fun x => ?_⟩
      · cases b <;> cases a <;> unfold minimal <;> decide
      · cases b <;> cases a <;> cases x <;> unfold minimal <;> decide
  post := fun a x => diracDist (relay a x)

private theorem single (h : Rate q) (b : Bool) (i : Method) (w : Word) :
    (output h (simple b) i).w w = mass q (plan (A,second b,B)) i w := by
  simp [output,simple,pushKernel,NoisyTrials.report,diracDist]

private theorem three (h : Rate q) (b : Bool) (i : Method) (w : Word) :
    (output h (mixed h b) i).w w =
      q * mass q (tryPlan b (some false)) i (lastBit w) +
      q * mass q (tryPlan b (some true)) i w +
      (1-2*q) * (if w.1 then
        if w.2 then mass q (tryPlan b none) i (false,true) +
          mass q (tryPlan b none) i (true,true) else 0
        else mass q (tryPlan b none) i (w.2,false)) := by
  change (∑ a : Option Bool, (lottery h).w a * ∑ x : Word, mass q (tryPlan b a) i x *
    (diracDist (relay a x)).w w) = _
  rw [Fintype.sum_option,Fintype.sum_bool]
  rcases w with ⟨x,y⟩
  cases x <;> cases y <;>
    simp [diracDist,lottery,Fintype.sum_prod_type,relay,lastBit,TurnRecord.flip] <;> ring

theorem singleShift (h : Rate q) (b : Bool) (i : Method) (w : Word) :
    mass q (target b) i w - (output h (simple b) i).w w =
      if i = pass ∧ w.1 then (if w.2 then q*(1-2*q) else -(q*(1-2*q))) else 0 := by
  rw [single]
  rcases w with ⟨x,y⟩
  cases x <;> cases y <;> cases i <;>
    simp [mass,bit,target,plan,A,B,otherU,AdaptiveTrials.get] <;> ring

theorem tripleShift (h : Rate q) (b : Bool) (i : Method) (w : Word) :
    mass q (target b) i w - (output h (mixed h b) i).w w =
      if i = delay then
        if w.1 then (if w.2 then -((1-2*q)*mid q) else (1-2*q)*high q)
        else if w.2 = b then -((1-2*q)^2*(1-q)) else 0
      else 0 := by
  rw [three]
  rcases w with ⟨x,y⟩
  cases x <;> cases y <;> cases i <;> cases b <;>
    simp [mass,bit,target,tryPlan,plan,lastBit,TurnRecord.flip,A,B,V,Z,otherU,TurnRecord.second,AdaptiveTrials.get,
      high,mid] <;> ring

theorem singleCost (h : Rate q) (b : Bool) :
    error h (target b) (simple b) = q*(1-2*q)/4 := by
  have n := mul_nonneg h.1 (show 0 ≤ 1-2*q by linarith [h.2])
  simp only [error,cost,tvDist,NoisyTrials.report,singleShift,Fintype.sum_prod_type,Fintype.sum_bool]
  norm_num [abs_of_nonneg n,show reverse ≠ pass from by decide,
    show delay ≠ pass from by decide,show hold ≠ pass from by decide]
  ring

theorem tripleCost (h : Rate q) (b : Bool) :
    error h (target b) (mixed h b) = high q*(1-2*q)/4 := by
  have k : 0 ≤ 1-2*q := by linarith only [h.2]
  have u : 0 ≤ 1-q := by linarith only [h.2]
  have n := mul_nonneg k (show 0 ≤ high q from sq_nonneg _)
  have j := mul_nonneg k (show 0 ≤ mid q from mul_nonneg h.1 u)
  have v := mul_nonneg (sq_nonneg (1-2*q)) u
  simp only [error,cost,tvDist,NoisyTrials.report,tripleShift,Fintype.sum_prod_type,Fintype.sum_bool]
  cases b <;> norm_num [abs_of_nonneg n,abs_of_nonneg j,abs_of_nonneg v,
    show reverse ≠ delay from by decide,show hold ≠ delay from by decide,
    show pass ≠ delay from by decide] <;>
    unfold high mid <;> ring

theorem exact (h : Rate q) (s tag b : Bool) :
    IsLeast (Set.range (error h (change s tag (target b)))) (price q) := by
  constructor
  · rcases le_total q (high q) with v|v
    · exact ⟨lift s tag (simple b),by rw [errorEq,singleCost,price,min_eq_left v]⟩
    · exact ⟨lift s tag (mixed h b),by rw [errorEq,tripleCost,price,min_eq_right v]⟩
  · rintro _ ⟨v,rfl⟩
    exact lower h (violates q s tag b) v

#print axioms singleShift
#print axioms tripleShift
#print axioms singleCost
#print axioms tripleCost
#print axioms exact

end
end Replacement
