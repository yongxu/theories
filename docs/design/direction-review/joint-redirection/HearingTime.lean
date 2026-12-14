import ReviewBudget
import Rebuild
import AfterDeparture

/-!
A fixed time budget measured from the start of the hearing. A notice,
a unit of report delay and a contact attempt each take one slot. The
report is a supplied projection of a saved encounter, not a free probe
of the present inventory. The inventory is unchanged during the hearing.
-/
set_option autoImplicit false
namespace JointDecision.Attempts
open Hidden Composite Finset OneWindow RosterRevoke
universe u v
variable {G : Type u} [Group G] [DecidableEq G] {d : Two G}
  {P : Finset Nat} {O : Type v}

def note (d : Two G) (P : Finset Nat) (keep : Call G → O) (i : P) :=
  keep (d.a,d.mark i)

/-- The record used here is the projection of the actual last live
call. Whether such a log is retained is a separate assumption. -/
theorem saved (fr : d.Free) (P : Finset Nat) (keep : Call G → O) :
    ∃ L, ∀ i : P, ∃ p, Live d.seed (L ++ [p]) ∧
      run d.seed (L ++ [p]) = scene d P i ∧ keep p = note d P keep i := by
  obtain ⟨L,_,_,h⟩ := histories fr P
  exact ⟨L,fun i => ⟨_,(h i i.property).1,(h i i.property).2.2.1,rfl⟩⟩

open Classical in
noncomputable def count (f : P → O) (o : O) := (univ.filter (fun i => o = f i)).card

theorem few (f : P → O) (o : O) (k : Nat) :
    SmallCover.Small k (fun i => o = f i) ↔ count f o ≤ k := by
  classical
  let S := (univ : Finset P).filter (fun i => o = f i)
  have eq : (fun i => o = f i) = (fun i => i ∈ S.toList) := by
    funext i; simp [S]
  rw [eq,SmallCover.smallList (nodup_toList S),length_toList]
  rfl

theorem covered (f : P → O) (o : O) (i : P) (seen : o = f i) : 0 < count f o := by
  classical
  exact Finset.card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,seen⟩⟩

theorem hearingCost (c : Nat) :
    (∀ t, byTime late 2 (AfterDeparture.schedule t) c JointPoll.all) ↔ 3 ≤ c := by
  simpa only [zero_add,JointPoll.enoughTime,byTime,Nat.add_zero] using AfterDeparture.deadline 0 c

def booked (d : Two G) (P : Finset Nat) (due : Nat) (old : Plan G)
    (keep : Call G → O) (delay : O → Nat) :=
  ∃ c, c ≤ due ∧ hearing d P AfterDeparture.schedule c (due-c) old
    (note d P keep) (fun o => due-c-delay o)

/-- The old policy may succeed on some histories, but on one history
there is no length of time for which it solves the task. The revision
gets whatever time is left after notices and the saved report. -/
theorem singleClock (fr : d.Free) (nonunit : spacing P ≠ 1)
    (due : Nat) (old : Plan G) (keep : Call G → O) (delay : O → Nat)
    (fails : ∃ h, ∀ k, ¬ reacts d P k h old) :
    booked d P due old keep delay ↔
      ∀ i : P, let f := note d P keep
               3 + delay (f i) + count f (f i) ≤ due := by
  let f := note d P keep
  obtain ⟨x,bad⟩ := fails
  have answer (c : Nat) :
      hearing d P AfterDeparture.schedule c (due-c) old f (fun o => due-c-delay o) ↔
        3 ≤ c ∧ ∀ o, count f o ≤ due-c-delay o := by
    rw [sharedScan fr (mt (blocks fr) nonunit) _ _ _ _ _ _ ⟨x,bad _⟩,hearingCost]
    simp only [few]
  constructor
  · rintro ⟨c,_,ok⟩ i
    obtain ⟨early,bound⟩ := (answer c).mp ok
    have pos := covered f (f i) i rfl
    have left := bound (f i)
    change 3 + delay (f i) + count f (f i) ≤ due
    omega
  · intro budget
    change ∀ i, 3 + delay (f i) + count f (f i) ≤ due at budget
    refine ⟨3,by have := budget x;omega,(answer 3).mpr ⟨le_rfl,fun o => ?_⟩⟩
    by_cases seen : ∃ i, o = f i
    · obtain ⟨i,rfl⟩ := seen
      have := budget i
      omega
    · apply (few ..).mp
      exact ⟨[],Nat.zero_le _,fun i eq => (seen ⟨i,eq⟩).elim⟩

end JointDecision.Attempts
