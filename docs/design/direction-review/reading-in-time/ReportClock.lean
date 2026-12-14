import SavedCall

/-!
A single clock for a shared old scan and an arbitrary nonempty
relational report. Notices, report delay, and contact attempts share
one slot budget after the hearing starts.
-/
set_option autoImplicit false
namespace JointDecision.Attempts
open Composite Hidden Inquiry OneWindow RosterRevoke

-- Number of elements satisfying a predicate on a finite type.
open Classical in
noncomputable def width {X : Type*} (p : X → Prop) [Fintype X] :=
  (Finset.univ.filter p).card

/-- A predicate on a finite type has a cover of size at most `k` iff
its width is at most `k`. -/
theorem smallWidth {X : Type*} [Fintype X] (p : X → Prop) (k : Nat) :
    SmallCover.Small k p ↔ width p ≤ k := by
  classical
  let S := (Finset.univ : Finset X).filter p
  have eq : p = (fun x => x ∈ S.toList) := by
    funext x
    simp [S]
  change SmallCover.Small k p ↔ S.card ≤ k
  rw [eq, SmallCover.smallList (Finset.nodup_toList S), Finset.length_toList]

universe u v
variable {G : Type u} [Group G] [DecidableEq G] {d : Two G}
  {P : Finset Nat} {O : Type v}

/-- Hearing with a shared old scan, `AfterDeparture.schedule`, and a
relational report whose delay and remaining attempts share `due`. -/
def review (d : Two G) (P : Finset Nat) (due : Nat) (old : Plan G)
    (tell : P → O → Prop) (delay : O → Nat) : Prop :=
  ∃ c, c ≤ due ∧
    canWait (fun (_ : Nat) (h : P) => d.reading (scene d P h))
      (fun _ t => byTime late 2 (AfterDeparture.schedule t) c)
      (fun h _ => reacts d P (due - c) h old)
      (fun h _ o => tell h o)
      (fun h _ o => reacts d P (due - c - delay o) h)

/-- When one history fails the old policy at every horizon and every
history admits some report, review succeeds within `due` iff every
realized report leaves room for the hearing, its delay, and its fiber
width. -/
theorem reviewClock (fr : d.Free) (nonunit : spacing P ≠ 1)
    (due : Nat) (old : Plan G) (tell : P → O → Prop) (delay : O → Nat)
    (fails : ∃ h, ∀ k, ¬ reacts d P k h old)
    (total : ∀ h, ∃ o, tell h o) :
    review d P due old tell delay ↔
      ∀ h o, tell h o → 3 + delay o + width (fun i => tell i o) ≤ due := by
  obtain ⟨x, bad⟩ := fails
  let t₀ := false
  have same (h : P) : d.reading (scene d P x) = d.reading (scene d P h) :=
    funext fun i => propext ((scan fr P x i).trans (scan fr P h i).symm)
  have answer (c : Nat) :
      canWait (fun (_ : Nat) (h : P) => d.reading (scene d P h))
        (fun _ t => byTime late 2 (AfterDeparture.schedule t) c)
        (fun h _ => reacts d P (due - c) h old)
        (fun h _ o => tell h o)
        (fun h _ o => reacts d P (due - c - delay o) h) ↔
        3 ≤ c ∧ ∀ o, width (fun i => tell i o) ≤ due - c - delay o := by
    rw [reviewable fr (mt (blocks fr) nonunit) _ _ (fun _ _ => grows ..) _ _
      (fun o => due - c - delay o)]
    constructor
    · rintro ⟨teams, must, _, few⟩
      refine ⟨(hearingCost c).mp fun t =>
        grows _ _ _ _ (fun _ _ => trivial) (must x t (bad (due - c))), fun o => ?_⟩
      refine (smallWidth _ _).mp (SmallCover.restrictTo (few o) fun h msg => ⟨t₀, ?_, msg⟩)
      exact grows _ _ _ _ (fun _ yes => ⟨x, ⟨t₀, bad (due - c)⟩, yes, same h⟩)
        (must x t₀ (bad (due - c)))
    · rintro ⟨early, bound⟩
      refine ⟨fun _ => JointPoll.all, fun _ t _ => (hearingCost c).mpr early t,
        fun h _ _ => total h, fun o => ?_⟩
      exact SmallCover.restrictTo ((smallWidth _ _).mpr (bound o)) fun _ ⟨_, _, msg⟩ => msg
  constructor
  · rintro ⟨c, _, ok⟩ h o ho
    obtain ⟨early, bound⟩ := (answer c).mp ok
    have pos : 0 < width (fun i => tell i o) := by
      classical
      exact Finset.card_pos.mpr ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩⟩
    have left := bound o
    omega
  · intro budget
    obtain ⟨ox, hox⟩ := total x
    have hx := budget x ox hox
    refine ⟨3, by omega, (answer 3).mpr ⟨le_rfl, fun o => ?_⟩⟩
    by_cases seen : ∃ h, tell h o
    · obtain ⟨h, ho⟩ := seen
      have := budget h o ho
      omega
    · exact (smallWidth _ _).mp ⟨[], Nat.zero_le _, fun h ho => (seen ⟨h, ho⟩).elim⟩

end JointDecision.Attempts
