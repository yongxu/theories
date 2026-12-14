import RenewalColumns
import RecordCompletion

/-!
# Precisely when finite experiments are enough for this law

Even one exclusion can demand a use that every finite history misses.
Unbounded dry stocks by themselves do not produce this obstruction.
-/
set_option autoImplicit false
namespace RenewalLimit

open RenewalLaw UseLine Intrinsic.Formation DiagramEvidence ContinuationChoice RenewalProfile
open RenewalColumns (rawRecords)
open ProbeBank RecordLimit ChoiceTests CommonTest SmallCover
universe u
variable {X : Type u} {f : X → State} {x y : X}

theorem compactIff :
    (∀ K, BinaryEvidence.Binary K → RecordCompletion.Local (part law (source f)) K →
        Accounts (part law (source f)) K) ↔ Bare f ∨ Bounded f :=
  (RecordCompletion.limitIff finitePorts finiteOutputs (supplied f)).symm.trans records

def afterStore : Test ports := ⟨Nat,line .store,wf .store⟩

theorem renewable :
    usable law (source f) x afterStore ↔ 0 < (f x).2 := by
  change MayUse law (Builds law (prepare (f x))) (line .store) ↔ _
  rw [mayUse_builds_iff_of_determinate deterministic (produced (f x)),unbounded]
  constructor
  · intro all
    exact ((recovery _ ((f x).1+2)).mp (all _)).resolve_left (by omega)
  · rintro h (_|k)
    · exact fun n m => (Nat.not_lt_zero _ m).elim
    · exact (recovery _ _).mpr (.inr h)

/-- Pick x over y with explicit exclusion. In every other row y is
picked against another dry option; the other choice is left unclassified. -/
def record (f : X → State) (y x : X) := star (fun a => (f a).2 = 0) y x

theorem full (dry : (f y).2 = 0) (returns : 0 < (f x).2) :
    Raw (usable law (source f)) (record f y x) := by
  apply (rawStar (U := fun a => (f a).2 = 0) dry).mpr
  exact ⟨afterStore,renewable.mpr returns,fun _ z p => (Nat.ne_of_gt (renewable.mp p)) z⟩

theorem fragments (dry : (f y).2 = 0) (returns : 0 < (f x).2) :
    Fragments (part law (source f)) (record f y x) :=
  pieces finitePorts finiteOutputs (supplied f) (binaryMenus (starBinary _ _ _)) (full dry returns)

theorem whole (dry : (f y).2 = 0) (returns : 0 < (f x).2) :
    Accounts (part law (source f)) (record f y x) ↔ Bounded f := by
  constructor
  · intro fit
    obtain ⟨t,yes,miss⟩ := ChoiceTests.uncovered.mp
      ((starIff (U := fun a => (f a).2 = 0) dry).mp fit)
    obtain ⟨k,h⟩ := finiteBound t
    refine ⟨k,fun a z => Nat.le_of_not_lt fun large => ?_⟩
    exact miss a z ((available _).mpr (h _ _ (Nat.le_of_lt large) ((available _).mp yes)))
  · exact fun h => expand (rawRecords.mpr (.inr h) _ (full dry returns))

/-- All states are actual histories of the same law. The smaller family
uses unbounded dry stocks. Both witness that the two bounds are distinct. -/
theorem dryOnly :
    let f := fun n : Nat => (n,0)
    ¬ Sufficient law (source f) ∧
      ∀ K, Raw (usable law (source f)) K → Raw (part law (source f)) K := by
  intro f
  refine ⟨fun h => ?_,rawRecords.mpr (.inl (fun _ => rfl))⟩
  obtain ⟨b,m⟩ := bankIff.mp h
  exact Nat.not_succ_le_self _ (m (b+1) rfl)

theorem allStates :
    let K := record (id : State → State) (0,0) (0,1)
    BinaryEvidence.Binary K ∧ Raw (usable law (source id)) K ∧
      Fragments (part law (source id)) K ∧ ¬ Accounts (part law (source id)) K := by
  intro K
  refine ⟨starBinary _ _ _,full rfl (Nat.zero_lt_succ _),
    fragments rfl (Nat.zero_lt_succ _),fun fit => ?_⟩
  obtain ⟨b,m⟩ := (whole (f := id) (x := (0,1)) (y := (0,0)) rfl (Nat.zero_lt_succ _)).mp fit
  exact Nat.not_succ_le_self _ (m (b+1,0) rfl)

#print axioms compactIff
#print axioms renewable
#print axioms full
#print axioms fragments
#print axioms whole
#print axioms dryOnly
#print axioms allStates

end RenewalLimit
