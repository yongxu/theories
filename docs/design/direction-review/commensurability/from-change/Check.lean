import ProofAudit
import Fork
import Separation
import Limits
import Histories

set_option autoImplicit false
open Dao.Core.Unfolding Dao.Core.LandedCatch Dao.Core.Composition
open Change Fishery

/-- The observed loss bound actually rules out a safe run in the
small lake for each reader succeeding in the large one. -/
example (rule : Nat → List (Nat × Bool × Bool) → Bool) (k : Nat)
    (large : SafeYield 4 7 (fun n => rule n (fishingLog (catchAndMenu 4) 7 n)) k)
    (enough : 4 ≤ k+2) :
    ∃ t, Reach (fleet 4 (fun n => rule n (fishingLog (catchAndMenu 4) 4 n)))
      (State.fishing 4 0) t ∧ brood t = 1 := by
  let cap : Bool → Nat := fun w => if w then 4 else 1
  have mem : When.Recall (records (catchAndMenu 4) 1 4) := logRecall cap _
  exact forcedRun _ cap 4 2 mem false true (by decide) rfl rule k large enough

-- A survey one turn later cannot even reduce the worst loss from three to two.
example : ¬ Deliver (records (surveyAt 2) 1 4) 4 (fun w => if w then 4 else 1)
    (fun w k => (if w then 4 else 1) ≤ k+2) := by
  let cap : Bool → Nat := fun w => if w then 4 else 1
  have mem : When.Recall (records (surveyAt 2) 1 4) := logRecall cap _
  exact (lostIff _ cap 4 2 (by decide) mem).mpr
    ⟨false,true,forcedRun _ cap 4 2 mem false true (by decide) rfl⟩

example (R : TotalPreorder {a // Enabled (paired 4) (atCatch 1 4 1) a}) :
    ¬ SafeOrder (fun i a => protects (paired 4) (demand 1) 0 (atCatch 1 4 1) i a.val) R.le :=
  enabledObstruction _ _ (pairCross (by decide) (by decide)) R

-- Every finite subfamily of the thresholds is achievable.
example (xs : List Nat) :
    Win Limits.P (Together (fun i : {a // a ∈ xs} => Limits.bound i.val)) 1 none := by
  apply finiteTogether _ _ _ Limits.everyPair
    (fun i : {a // a ∈ xs} => Limits.bound i.val) (fun i => Limits.stable i.val)
  · exact ⟨xs.attach,fun i => by simp⟩
  · exact fun i => Limits.infiniteGap.1.1 i.val

-- Yet all attainable persistent guarantees cannot be realised at once.
example : ¬ ∃ F, Front Limits.P 1 none F ∧
    ∀ X, Front Limits.P 1 none X → ∀ t, F t → X t := by
  rintro ⟨F,h,sub⟩
  apply Limits.infiniteGap.1.2
  have inv : Invariant Limits.P (Together Limits.bound) :=
    fun x a y e all i => Limits.stable i x a y e (all i)
  refine (frontIff inv).mpr ⟨F,h,?_⟩
  intro t ht i
  obtain ⟨X,f,s⟩ := (frontIff (Limits.stable i)).mp (Limits.infiniteGap.1.1 i)
  exact s t (sub X f t ht)

-- Even the process with just one state and one action admits
-- a presentation with no exact returns, yet the same original tests.
example :
    let P : Process Unit Unit := ⟨fun _ _ _ => True⟩
    let Q := History.unfolded P ()
    let x := History.start P ()
    (∀ w, Trace Q x w x → w = []) ∧ Live Q (fun _ => True) x ∧
      (∀ w, ∃ z, Trace Q x w z) := by
  intro P Q x
  have h := History.forget P ()
  refine ⟨fun _ tr => History.noReturn P () tr,
    (History.maintenance P Q _ h (fun _ => True) x).mpr ?_,?_⟩
  · exact ⟨fun _ => True,fun _ _ => ⟨trivial,(),⟨(),trivial⟩,fun _ _ => trivial⟩,trivial⟩
  · intro w
    have original : Trace P () w () := by
      induction w with
      | nil => exact .nil _
      | cons _ _ ih => exact .cons trivial ih
    obtain ⟨z,path,_⟩ := (History.samePaths P () x w ()).mp original
    exact ⟨z,path⟩

run_cmd Audit.auditModules [`Power, `Decision, `Front, `Branches, `Ball, `Continue,
  `Records, `Policy, `When, `Fishery, `Fork, `Limits, `Separation, `Histories]
