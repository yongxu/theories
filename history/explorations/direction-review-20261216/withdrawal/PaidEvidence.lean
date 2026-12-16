import AmountPrice
import ShortPaths

/-!
A new permission: before a permanent notice, temporarily mute B, test
the remaining response at the full support against a chosen threshold,
and reset. Each answer costs one unit. There is no direct access to
the split. Only the terminal message and the old learned table pass on.
-/
namespace PaidEvidence

open EncounterEntry (runTree)
open ShortPaths (Oracle Tree cost fork)
open NamedRecovery (Notice)
open SharedYield
open Support (Mask)
open Dao.Core.Observation (ExactSummary)

def probe (s : Mask) (i : Fin 50) : Oracle :=
  fun k => decide (k ≤ value s i id s)

theorem reveals (s : Mask) (i : Fin 50) :
    probe s i = fun k => decide (k ≤ i.val+1) := by
  funext k
  rw [probe,withdrawB]

def used (s : Mask) (t : Tree) (i : Fin 50) := cost (probe s i) t
def say (s : Mask) (t : Tree) (i : Fin 50) := runTree (probe s i) t

/-- Pay before the bills begin. Preserve every run sustainable from
the earlier 96 units, for every subsequent notice and mask. -/
def funded (s : Mask) (t : Tree) (deadline cash : Nat) :=
  ∀ i, used s t i ≤ deadline ∧ used s t i ≤ cash ∧
    ∀ (d : Notice Bool) (x : Mask), lasts s i d x →
      Linked.Lasts (cash - used s t i) (value s i d x)

def feasible {C : Type} (s whole : Mask) (goal : C → Fin 50 → Prop)
    (deadline cash : Nat) :=
  ∃ t : Tree, ExactSummary goal (AmountPrice.report s whole (say s t)) ∧
    funded s t deadline cash

def central (i : Fin 50) := i.val = 24 ∨ i.val = 25
instance : DecidablePred central := fun i => by unfold central; infer_instance

/-- Only the two central allocations ever leave exactly 26. -/
theorem fragile (s : Mask) (i : Fin 50) (d : Notice Bool) (x : Mask)
    (e : value s i d x = 26) : central i := by
  rw [amount,share] at e
  unfold central
  cases a : d false <;> cases b : d true <;> cases c : Support.present s x <;>
    simp [a,b,c] at e <;> omega

theorem reserve (s : Mask) (t : Tree) (deadline cash : Nat) (f : funded s t deadline cash)
    (i : Fin 50) (h : central i) : used s t i + 96 ≤ cash := by
  have witness : ∃ d, value s i d s = 26 := by
    rcases h with a|a
    · refine ⟨(!·),?_⟩
      rw [amount,if_pos ((Support.presentIff _ _).mpr (fun _ e => e)),share,a]
      rfl
    · exact ⟨id,by rw [withdrawB,a]⟩
  obtain ⟨d,e⟩ := witness
  have old : lasts s i d s := by rw [lasts,e,Linked.at26]
  have later := (f i).2.2 d s old
  rw [e,Linked.at26] at later
  omega

theorem spare {b y : Nat} (money : 83 ≤ b) (large : 27 ≤ y) : Linked.Lasts b y := by
  rw [Linked.lastsIff]
  exact ⟨by omega,le_trans (lessNeeded large _) (le_trans
    (by decide : Linked.need 27 17 Linked.prefix ≤ 83) money)⟩

private theorem sufficient (s : Mask) (t : Tree) (deadline cash : Nat) (base : 96 ≤ cash)
    (time : ∀ i, used s t i ≤ deadline) (few : ∀ i, used s t i ≤ 7)
    (save : ∀ i, central i → used s t i + 96 ≤ cash) : funded s t deadline cash := by
  intro i
  have small := few i
  refine ⟨time i,by omega,?_⟩
  intro d x old
  rw [lasts,enough] at old
  by_cases e : value s i d x = 26
  · have left := save i (fragile s i d x e)
    rw [e,Linked.at26]
    omega
  · exact spare (by omega) (by omega)

def binary : Nat → Nat → Tree
  | 0, low => .stop low
  | k+1, low => fork (low+2^k) (binary k low) (binary k (low+2^k))

def plan (quick : Bool) : Tree :=
  if quick then
    fork 26
      (fork 17 (binary 4 1) (fork 25 (binary 3 17) (.stop 25)))
      (fork 35 (fork 27 (.stop 26) (binary 3 27)) (binary 4 35))
  else
    fork 26 (fork 25 (binary 5 1) (.stop 25)) (fork 27 (.stop 26) (binary 5 27))

def length (quick : Bool) (i : Fin 50) : Nat :=
  if central i then (if quick then 3 else 2) else (if quick then 6 else 7)

theorem paths (s : Mask) (quick : Bool) (i : Fin 50) :
    say s (plan quick) i = i.val+1 ∧ used s (plan quick) i = length quick i := by
  rw [say,used,reveals]
  revert i quick
  decide

/-- The two realized trees certify the upper bounds. -/
theorem achieves (s whole : Mask) (quick : Bool) (deadline cash : Nat)
    (time : (if quick then 6 else 7) ≤ deadline) (money : (if quick then 99 else 98) ≤ cash) :
    feasible s whole (AmountPrice.price s) deadline cash := by
  refine ⟨plan quick,?_,?_⟩
  · rw [AmountPrice.noHelp,AmountPrice.priceIff]
    intro i j eq
    rw [(paths s quick i).1,(paths s quick j).1] at eq
    exact Fin.ext (Nat.succ.inj eq)
  · apply sufficient _ _ _ _ (by split at money <;> omega)
    · intro i
      rw [(paths s quick i).2,length]
      split_ifs at * <;> omega
    · intro i
      rw [(paths s quick i).2,length]
      split_ifs <;> omega
    · intro i h
      rw [(paths s quick i).2,length,if_pos h]
      split_ifs at * <;> omega

/-- Exact for every terminal encoding, without fixing either the
probe thresholds or the order of adaptive questions. -/
theorem frontier (s whole : Mask) (deadline cash : Nat) :
    feasible s whole (AmountPrice.price s) deadline cash ↔
      6 ≤ deadline ∧ 98 ≤ cash ∧ (7 ≤ deadline ∨ 99 ≤ cash) := by
  constructor
  · rintro ⟨t,exactly,f⟩
    rw [AmountPrice.noHelp,AmountPrice.priceIff] at exactly
    have inj : Function.Injective fun i => runTree (probe s i) t := fun i j e => exactly i j e
    have count (k : Nat) (fits : deadline ≤ k) :=
      ShortPaths.size (probe s) t inj k (fun i => le_trans (f i).1 fits)
    have six : 6 ≤ deadline := by
      by_contra! small
      have n := count 5 (by omega)
      have bound := ShortPaths.atMost 5 t
      change _ ≤ 32 at bound
      omega
    have a := reserve s t deadline cash f 24 (by decide)
    have b := reserve s t deadline cash f 25 (by decide)
    unfold used at a b
    have two := ShortPaths.bottleneck (probe s 24) (probe s 25) (probe s 0) t
      (fun h => (by decide : (24 : Fin 50) ≠ 25) (inj h))
      (fun h => (by decide : (24 : Fin 50) ≠ 0) (inj h))
      (fun h => (by decide : (25 : Fin 50) ≠ 0) (inj h))
    refine ⟨six,by omega,?_⟩
    by_contra! tight
    have n := count 6 (by omega)
    have bound := ShortPaths.short (probe s 24) 6 2 t (by omega) (by decide)
    change _ + 16 ≤ 65 at bound
    omega
  · rintro ⟨six,c,seven|more⟩
    · exact achieves s whole false _ _ seven c
    · exact achieves s whole true _ _ six more

def once : Tree := fork 26 (.stop 0) (.stop 1)

theorem onceReads (s : Mask) (i : Fin 50) :
    say s once i = (if high i then 1 else 0) ∧ used s once i = 1 := by
  rw [say,used,reveals,once,fork,runTree,cost,high]
  by_cases h : 25 ≤ i.val
  · simp [h,show 26 ≤ i.val+1 by omega,runTree,cost]
  · simp [h,show ¬26 ≤ i.val+1 by omega,runTree,cost]

/-- Asking only which withdrawals are sustainable costs exactly
one question and one additional unit. -/
theorem life (s whole : Mask) (deadline cash : Nat) :
    feasible s whole (AmountPrice.persists s) deadline cash ↔
      1 ≤ deadline ∧ 97 ≤ cash := by
  constructor
  · rintro ⟨t,exactly,f⟩
    rw [AmountPrice.noHelp,AmountPrice.persistsIff] at exactly
    have one : 1 ≤ used s t 24 := by
      cases t with
      | stop y =>
        exact ((by decide : high 24 ≠ high 25) (exactly 24 25 rfl)).elim
      | ask p u => rw [used,cost]; omega
    have save := reserve s t deadline cash f 24 (by decide)
    exact ⟨le_trans one (f 24).1,by omega⟩
  · rintro ⟨time,cash'⟩
    refine ⟨once,?_,?_⟩
    · rw [AmountPrice.noHelp,AmountPrice.persistsIff]
      intro i j e
      rw [(onceReads s i).1,(onceReads s j).1] at e
      cases a : high i <;> cases b : high j <;> simp_all
    · apply sufficient _ _ _ _ (by omega)
      · intro i; rwa [(onceReads s i).2]
      · intro i; rw [(onceReads s i).2]; decide
      · intro i _; rw [(onceReads s i).2]; exact cash'

#print axioms reveals
#print axioms fragile
#print axioms reserve
#print axioms spare
#print axioms paths
#print axioms achieves
#print axioms frontier
#print axioms onceReads
#print axioms life

end PaidEvidence
