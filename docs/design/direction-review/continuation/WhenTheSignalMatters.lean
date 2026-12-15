import FirstReturnSignal

/-!
The sender was not an input to the receiver. It is a separate question
whether a site can choose the contacts that would have informed it.
Compare timing, preparation cost and the actual supply of evidence.
-/
set_option autoImplicit false
namespace ContinuationChoice.Encounter.Field
open Composite Finset
open JointDecision.Attempts.Futures.Handoff
open Four

set_option maxRecDepth 4096
variable {s : Scene M}

/-- These sites have access to both complete registers at the meeting.
The positive rule in runTogether uses only one bit from each. -/
def joint (s : Scene M) := (s.cell c,s.cell f)

theorem unseen (s : Scene M) (j : Change) :
    joint (touch s j.call) = joint s := by
  cases j <;> unfold joint <;> rw [Change.call,
    away s c (by decide) (by decide) (by decide),
    away s f (by decide) (by decide) (by decide)]

theorem turn (p : Ready s) (j : Change) :
    v ∈ (touch s j.call).stock ↔ if j = .first then v ∈ s.stock else v ∉ s.stock := by
  have on := (invariant p j).1
  change v ∈ step s.stock j.call.1 j.call.2 ↔ _
  rw [step,if_pos on]
  cases j
  · rw [Change.call,products.2.2,other _ (by decide : v ≠ u),if_pos rfl]
  · rw [Change.call,products.1,target,if_neg (by decide)]

/-- Silence here is a real limitation. A message is not free even when
the two final decision makers could pool their entire registers. -/
def attainable (n : Nat) :=
  ∃ (F : Scene M → Scene M) (π : Memory × Memory → Bool),
    Relay.Run (lab M) n F ∧
    ∀ L, let t := arrive L
      (F t).stock = t.stock ∧ both 1 t.stock c f (π (joint (F t)))

theorem exactCost (n : Nat) : attainable n ↔ 2 ≤ n := by
  constructor
  · rintro ⟨F,π,runF,ok⟩
    by_contra! short
    have demand (L : List Change) : π (joint (arrive L)) = true ↔ v ∈ (arrive L).stock := by
      obtain ⟨back,works⟩ := ok L
      rw [shortSilent runF short back] at works
      have on := possible (fromStart L).2.2.present (show enabled fixed c f by decide)
      rw [criterion on,products.2.1] at works
      exact works
    have m (j : Change) : arrive [j] = touch formed j.call := by
      unfold arrive history evolves
      rw [List.foldl_append]
      rfl
    have h (j : Change) := demand [j]
    have l := h .first
    have r := h .second
    rw [m,unseen,turn formation.2.2.2,if_pos rfl] at l
    rw [m,unseen,turn formation.2.2.2,if_neg (by decide)] at r
    exact iff_not_self (l.symm.trans r)
  · intro time
    have once := oneContact (a,f)
    refine ⟨delivered,fun m => m.2.last && m.1.odd,(once.serial once).mono time,?_⟩
    intro L
    have p := (fromStart L).2.2
    have correct' := (correct p).1
    have ok : enabled (delivered (arrive L)).stock c f := by
      rw [returns]
      exact possible p.present (by decide)
    simp only [fires,input,decide_eq_true ok,Bool.true_and] at correct'
    exact ⟨returns _,correct'⟩

/-- Delaying the encounter can invalidate a perfect transmission. The
criterion is the net effect of all unobserved changes, not the elapsed time. -/
def hidden (p : Call M) :=
  (c ≠ p.1 ∧ c ≠ p.2 ∧ c ≠ p.1*p.2) ∧ (f ≠ p.1 ∧ f ≠ p.2 ∧ f ≠ p.1*p.2)

theorem samePair (s : Scene M) (L : Script M) (blind : ∀ p ∈ L, hidden p) :
    joint (evolves s L) = joint s := by
  induction L generalizing s with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨x,y⟩ := p
    obtain ⟨⟨l,r,z⟩,⟨u,v,w⟩⟩ := blind (x,y) (by simp)
    refine (ih (touch s (x,y)) (fun p m => blind p (by simp [m]))).trans ?_
    rw [joint,joint,away s _ l r z,away s _ u v w]

theorem delay (p : Ready s) (L : Script M) (blind : ∀ i ∈ L, hidden i)
    (on : enabled (evolves (delivered s) L).stock c f) :
    let t := evolves (delivered s) L
    both 1 t.stock c f (fires t (c,f)) ↔ (v ∈ s.stock ↔ v ∈ t.stock) := by
  intro t
  have same : joint t = joint (delivered s) := samePair _ L blind
  have atFirst : enabled (delivered s).stock c f := by
    rw [returns]
    exact possible p.present (by decide)
  have eq : fires t (c,f) = fires (delivered s) (c,f) := by
    have m : enabled t.stock c f := on
    simp only [fires,input,decide_eq_true atFirst,decide_eq_true m]
    rw [show t.cell f = _ from congrArg Prod.snd same,
      show t.cell c = _ from congrArg Prod.fst same]
    rfl
  rw [eq,criterion on,products.2.1,verdict p]

/-- An old capability of the receiving pair is genuinely lost at the
next preparation. The very same input bits now require the opposite reply. -/
theorem sameSignal :
    ∃ s t : Scene M, Ready s ∧ Ready t ∧
      input (delivered s) (c,f) = input (after t) (a,f) ∧
      ¬ ∃ π : Bool × Bool → Bool,
        both 1 (delivered s).stock c f (π (input (delivered s) (c,f))) ∧
        both 1 (after t).stock a f (π (input (after t) (a,f))) := by
  let t := touch formed (a,h)
  have p := formation.2.2.2
  have q : Ready t := (invariant p .second).2.2
  have old : v ∈ formed.stock := formation.2.1.symm ▸ Shared.identicalSteps.1
  have gap : v ∉ t.stock := by
    change v ∉ (touch formed Change.second.call).stock
    simp [turn p,old]
  have first := (verdict p).mpr old
  have next := (nextAttempt q).1.mpr gap
  have value {r : Scene M} {z : Call M} (h : fires r z = true) : input r z = (true,true) := by
    simp only [fires,Bool.and_eq_true] at h
    exact Prod.ext h.1.2 h.2
  have eq := (value first).trans (value next).symm
  refine ⟨formed,t,p,q,eq,?_⟩
  rintro ⟨π,l,r⟩
  rw [returns,criterion (possible p.present (by decide : enabled fixed c f)),products.2.1,eq] at l
  rw [l.mpr old,← next] at r
  exact gap ((nextAttempt q).2.mp r)

end ContinuationChoice.Encounter.Field
