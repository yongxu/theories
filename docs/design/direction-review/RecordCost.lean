import Replacement

/-!
# Count the full records affected, and give every one its exact price

Count raw trees and then classes separately. The same numerical
distance is attained for all four missing classes. For each target
we may choose the best procedure using only the reduced menu.
-/

namespace RecordCost

open LampOrder ProbeMenu LampRecords TransferError TurnRecord
open NoisyTrials GapProbe Method ProbeReport Dao.Analysis.Probability
noncomputable section

def present : List Tree :=
  [(A,B,B), (A,B,Z), (A,V,B), (A,V,Z),
   (B,A,A), (B,A,Z), (B,V,A), (B,V,Z)]

def bits := [false,true]
def missing := (bits ×ˢ (bits ×ˢ bits)).map fun t => tree (change t.1 t.2.1 (target t.2.2))
def types (L : List Tree) := (L.map (fun t => record (plan t))).eraseDups

theorem count :
    present.length = 8 ∧ missing.length = 8 ∧
    (types present).length = 7 ∧ (types missing).length = 4 ∧
    (types (present ++ missing)).length = 11 := by decide

theorem all :
    (present ++ missing).Nodup ∧
    (present ++ missing).all (fun t => decide (t ∈ successful)) = true ∧
    successful.all (fun t => decide (t ∈ present ++ missing)) = true := by decide

variable {p : Plan} {q : ℝ}

theorem exactly :
    permits ordered p ∧ BranchChoices.full p ↔ tree p ∈ present ∨ tree p ∈ missing := by
  rw [← enumeration,LampRecords.list,← List.mem_append]
  exact ⟨fun k => of_decide_eq_true (List.all_eq_true.mp all.2.2 _ k),
    fun k => of_decide_eq_true (List.all_eq_true.mp all.2.1 _ k)⟩

private theorem available (v : tree p ∈ present) : permits minimal p := by
  have k : present.all (fun t => decide
      ((t.1 = A ∨ t.1 = B) ∧ (t.2.1 = A ∨ t.2.1 = B ∨ t.2.1 = V) ∧
      (t.2.2 = A ∨ t.2.2 = B ∨ t.2.2 = Z))) = true := by decide
  have eq := List.all_eq_true.mp k _ v
  rw [decide_eq_true_eq] at eq
  obtain ⟨i,j,l⟩ := eq
  refine ⟨?_,fun b => ?_⟩
  · change p.first = A ∨ p.first = B at i
    unfold minimal
    tauto
  cases b
  · change p.second false = A ∨ p.second false = B ∨ p.second false = V at j
    unfold minimal
    tauto
  · change p.second true = A ∨ p.second true = B ∨ p.second true = Z at l
    unfold minimal
    tauto

theorem casesOf (v : tree p ∈ missing) :
    ∃ s tag b, p = change s tag (target b) := by
  obtain ⟨⟨s,tag,b⟩,_,e⟩ := List.mem_map.mp v
  refine ⟨s,tag,b,?_⟩
  have k := congrArg plan e
  rw [readsBack,readsBack] at k
  exact k.symm

def direct (k : permits minimal p) : Scheme where
  seeds := Unit
  finite := inferInstance
  coins := diracDist ()
  test := fun _ => p
  allowed := fun _ => k
  post := fun _ x => diracDist x

private theorem nothing (h : Rate q) (k : permits minimal p) :
    IsLeast (Set.range (error h p)) 0 := by
  constructor
  · have identical (i : Method) :
        output h (direct k) i = NoisyTrials.report h p i := by
      apply FinDist.ext
      intro w
      simp [output,pushKernel,direct,diracDist]
    exact ⟨direct k,by simp [error,cost,identical,tvDistSelf]⟩
  · rintro _ ⟨s,rfl⟩
    unfold error cost
    exact div_nonneg (add_nonneg (add_nonneg (add_nonneg (tvDistNonneg _ _)
      (tvDistNonneg _ _)) (tvDistNonneg _ _)) (tvDistNonneg _ _)) (by norm_num)

theorem exact (h : Rate q) (v : permits ordered p) (f : BranchChoices.full p) :
    IsLeast (Set.range (error h p)) (if tree p ∈ missing then price q else 0) := by
  split
  · obtain ⟨s,tag,b,rfl⟩ := casesOf ‹_›
    exact Replacement.exact h s tag b
  · exact nothing h (available ((exactly.mp ⟨v,f⟩).resolve_right ‹_›))

theorem lattice {u : WornPaths.Device} (ready : Restart.Ready u false) (h : Rate q)
    (v : ThreeRecords.reach u p) (f : BranchChoices.full p) :
    IsLeast (Set.range (error h p)) (if tree p ∈ missing then price q else 0) :=
  exact h ((physical ready p).mp v) f

theorem prices :
    price (1/4) = 1/32 ∧ price (2/5) = 9/500 ∧ price 0 = 0 ∧ price (1/2) = 0 := by
  norm_num [price,DelayDecision.high,min_def]

#print axioms count
#print axioms all
#print axioms exactly
#print axioms casesOf
#print axioms exact
#print axioms lattice
#print axioms prices

end
end RecordCost
