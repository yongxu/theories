import ThreeWaysBack

/-!
The two failures are witnessed by actual requests. Use of the old protocol
begins after the chosen number of new rounds. It includes the original
choice of events and does not itself run the new response rule.
-/
set_option autoImplicit false
namespace ContinuationChoice.Encounter.Field.Renew.Together
open Composite Finset
open JointDecision.Attempts
open Futures Handoff Handoff.Four Handoff.Four.Local
set_option maxRecDepth 4096

def old (p : Call M) (E : List Shared.Event) :=
  Shared.handlesAll (fromHere p).scene.stock (marks p) E

theorem notBoth {T : State M} {μ : Shared.Field M} {x y : M}
    (who : Shared.active T μ x)
    (more :
      let p := talk false x
      let S := finish T 2 p
      let ν := Shared.written T μ (path T 2 p)
      Shared.active S ν x ∧ Shared.active S ν y ∧ x ≠ y) :
    ¬ Shared.handlesAll T μ [.ask false] := by
  intro ok
  have solo := (ok.2 x who).2.2
  rw [Shared.handlesAll] at solo
  exact more.2.2 (solo.unique more.1 more.2.1)

set_option maxHeartbeats 3000000 in
theorem twoSpeakers :
    (∀ R, works (fromHere fromGoal) R) ∧ ¬ old fromGoal [.ask false] := by
  constructor
  · apply continueFrom
    constructor
    · constructor <;> decide +kernel
    · decide +kernel
  apply notBoth (x := key 0) (y := u)
  · unfold Shared.active
    decide +kernel
  dsimp only
  unfold Shared.active
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem lostAnswer :
    (∀ E, old returnToF E) ∧ ¬ works (fromHere returnToF) [([],0)] := by
  constructor
  · apply Shared.beyond (n := 0)
    unfold Shared.stays fits Several.between Shared.quiet
    decide +kernel
  exact fun ok => (by decide +kernel :
    v ∉ (act (atF (fromHere returnToF)) (c,f)).scene.stock) (recovered ok)

set_option maxHeartbeats 3000000 in
theorem restored :
    within 0 (fromHere toGoal).scene.stock ∧ waiting 0 (marks toGoal) ∧ Rest (fromHere toGoal) := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold within
    decide +kernel
  · unfold waiting standing permits
    decide +kernel
  · constructor <;> decide +kernel
  · decide +kernel

/-- After the one repair, do any finite number of new rounds (including
zero), then pass both the actual stock and the updated older marks to any
sequence of the original requests, changes and replacements. -/
def together (p : Call M) :=
  (fromHere p).scene.stock = whole ∧
    ∀ R, works (fromHere p) R ∧ ∀ E, later (fromHere p) (marks p) R E

theorem immediate {p : Call M} (h : together p) (E : List Shared.Event) : old p E := by
  simpa only [later,afterRounds,List.flatMap_nil,List.foldl_nil,recordedAt,performed,
    Shared.written,old] using (h.2 []).2 E

theorem oneReturn (p : Call M) : together p ↔ p = (g,u) := by
  constructor
  · intro h
    obtain ⟨x,y⟩ := p
    rcases onlyThree x y h.1 with one|one|one
    · rw [one] at h
      exact (lostAnswer.2 (h.2 _).1).elim
    · rw [one] at h
      exact (twoSpeakers.2 (immediate h [.ask false])).elim
    exact one
  · rintro rfl
    change together toGoal
    obtain ⟨b,w,r⟩ := restored
    refine ⟨(allThree toGoal (by decide)).2.2,fun R => ?_⟩
    have success := continueFrom r R
    exact ⟨success,handback b w R success⟩

set_option maxHeartbeats 3000000 in
/-- The failure of immediate handback after (u,d) can itself disappear.
Let the first new round begin by changing the first goal. This clears
its previous transmission. The remaining contacts are unrestricted
within the given rounds, including a second change bringing it back. -/
theorem afterChanging (L : List Change) (m : Nat) (R : List Round) (E : List Shared.Event) :
    later (fromHere fromGoal) (marks fromGoal) ((.first :: L,m) :: R) E := by
  let s := fromHere fromGoal
  let μ := marks fromGoal
  let rounds : List Round := (.first :: L,m) :: R
  have b : within 0 s.scene.stock := by
    unfold within
    decide +kernel
  have w : waiting 0 (Shared.tick s.scene.stock μ e d) := by
    unfold waiting standing permits
    decide +kernel
  have first : ∃ rest, performed s (rounds.flatMap script) = (e,d)::rest := by
    change ∃ rest, performed s ((e,d) ::
      (L.map Change.call ++ copies m ++ [(c,f)] ++ R.flatMap script)) = (e,d)::rest
    rw [performed]
    exact ⟨_,rfl⟩
  obtain ⟨rest,history⟩ := first
  have live : ∀ p ∈ rest, p ∈ allowed := by
    intro p mem
    apply allAllowed rounds
    apply cameFrom s
    rw [history]
    exact List.mem_cons_of_mem _ mem
  have ready : waiting 0 (recordedAt s μ (rounds.flatMap script)) := by
    rw [recordedAt,history,Shared.written]
    exact ⟨stillStanding w.1 _ _ live,notReset _ w.2 _ _ live⟩
  exact Shared.beyond (available ready (inRange b (twoSpeakers.1 rounds))) E

end ContinuationChoice.Encounter.Field.Renew.Together
