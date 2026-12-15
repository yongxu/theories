import RepeatedAnswer

/-!
Did the earlier history put the system in the right relation?
No assumption on its length, stock, registers or origin. Two short
continuations of the same scene characterize success on all rounds.
Their tests concern actual action and stock, with no test of Rest.
-/
set_option autoImplicit false
namespace ContinuationChoice.Encounter.Field.Renew
open Composite Finset
open JointDecision.Attempts.Futures.Handoff
open Four
set_option maxRecDepth 4096
variable {s : Net}

def listens (A C : Bool) (mark : Mark) (old : Prop) :=
  accepts mark A = false ∧
    (accepts ⟨mark.out,!A,mark.parity⟩ C = true ↔ old)

/-- The arrival from a must be quiet with either value. The response
to c is required in exactly one of these two histories. -/
theorem compare {A C : Bool} {m : Mark} {old : Prop}
    (left : listens A C m old) (right : listens (!A) C m (¬old)) :
    (old ↔ A ≠ C) ∧ m.parity = !C ∧ m.out = true ∧ m.last = m.parity := by
  obtain ⟨x,y,r⟩ := m
  cases A <;> cases C <;> cases x <;> cases y <;> cases r <;>
    simp_all [listens,accepts]

structure Tested (s : Net) : Prop where
  pre : enabled s.scene.stock a f
  next : enabled s.scene.stock c f
  free : a*f ∉ s.scene.stock
  responds : listens (read s a).out (read s c).out (read s f) (v ∈ s.scene.stock)

theorem required (j : Change) (ok : works s [([j],0)]) :
    enabled s.scene.stock j.call.1 j.call.2 ∧
    accepts (read s j.call.2) (read s j.call.1).out = false ∧ Tested (write s j.call) := by
  rw [works] at ok
  obtain ⟨first,no1,live,off,keep,back,on,demand,_⟩ := ok
  have active : enabled s.scene.stock j.call.1 j.call.2 := by cases j <;> exact first.1
  have h : ([j].map Change.call).foldl act s = write s j.call := (withoutReply no1).trans rfl
  rw [h] at live off keep back on demand
  rw [back] at on demand
  let t := write s j.call
  have af : enabled t.scene.stock a f := live.1
  have cost : t.scene.stock ⊆ step t.scene.stock a f := keep.2.1
  have fresh : a*f ∉ t.scene.stock := by
    rw [step,if_pos af] at cost
    exact fun m => (target _ _).mp (cost m) m
  have verdict := (criterion on _).mp demand
  rw [products.2.1,withoutReply off] at verdict
  change answer (double t a) (c,f) = true ↔ v ∈ t.scene.stock at verdict
  change enabled t.scene.stock c f at on
  rw [answer,oldStock,decide_eq_true on,Bool.true_and,twiceRight af,
    twiceOther af c (by decide) (by decide)] at verdict
  refine ⟨active,?_,af,on,fresh,?_,verdict⟩
  · simpa [quiet,answer,active] using no1
  · have quietFirst : answer t (a,f) = false := by
      simp only [copies,quiet,Bool.and_eq_true,Bool.not_eq_true'] at off
      exact off.1
    simpa [answer,af] using quietFirst

theorem reconstructed (one : works s [([.first],0)]) (two : works s [([.second],0)]) :
    Rest s := by
  obtain ⟨ed,doneD,didD⟩ := required _ one
  obtain ⟨ah,doneH,didH⟩ := required _ two
  simp only [Change.call] at ed ah doneD doneH didD didH
  have stayD (i : M) (k : i ≠ u) :
      i ∈ (write s (e,d)).scene.stock ↔ i ∈ s.scene.stock := by
    change i ∈ step s.scene.stock e d ↔ _
    rw [step,if_pos ed,products.2.2,other _ k]
  have changeH : v ∈ (write s (a,h)).scene.stock ↔ v ∉ s.scene.stock := by
    change v ∈ step s.scene.stock a h ↔ _
    rw [step,if_pos ah,products.1,target]
  have sameD (i : M) (l : i ≠ e) (r : i ≠ d) (k : i ≠ e*d) :=
    remote s i l r k
  have sameH (i : M) (l : i ≠ a) (r : i ≠ h) (k : i ≠ a*h) :=
    remote s i l r k
  have first := didD.responds
  rw [sameD a (by decide) (by decide) (by decide),
      sameD c (by decide) (by decide) (by decide),
      sameD f (by decide) (by decide) (by decide),stayD v (by decide)] at first
  have second := didH.responds
  rw [atLeft ah,sameH c (by decide) (by decide) (by decide),
      sameH f (by decide) (by decide) (by decide),changeH] at second
  obtain ⟨track,sync,here,idle⟩ := compare first second
  refine ⟨⟨?_,fun m => didD.free ((stayD _ (by decide : a*f ≠ u)).mpr m),
    track,sync,here,doneH,doneD⟩,idle⟩
  intro i m
  simp only [fixed,mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ah.1
  · exact ah.2.1
  · exact ed.1
  · exact ed.2.1
  · exact (stayD c (by decide)).mp didD.next.1
  exact (stayD f (by decide)).mp didD.next.2.1

theorem twoTests (s : Net) :
    (∀ rounds, works s rounds) ↔ works s [([.first],0)] ∧ works s [([.second],0)] :=
  ⟨fun ok => ⟨ok _,ok _⟩,fun h => continueFrom (reconstructed h.1 h.2)⟩

theorem exactState (s : Net) : (∀ rounds, works s rounds) ↔ Rest s :=
  ⟨fun ok => reconstructed (ok _) (ok _),continueFrom⟩

end ContinuationChoice.Encounter.Field.Renew
