import Scheduled
import Contrast
import BranchWitness

/-!
# Identical feasible words, different ability to regain the evidence

Use the existing branchProc and its word-history process unchanged.
At a common checkpoint the recorded events and the contact fields
agree. Only one process guarantees that the preparatory action can
actually take place. The final correction is a separate offered pool.
-/

namespace SecondChance

open Contact Remaining Scheduled ProcessLanguage
open Dao.Core.Unfolding

variable {V : Type} [DecidableEq V] {G : V → V → Prop}
  (m n : Nat) (e a : Edge G) (pool : Word G) (mask : V → Int) (sites : List V)
  (past rescue : Word G)

def emit : BranchAct → Word G
  | .a => past
  | .b => rescue

def recorded := wordProc branchProc .start

theorem sameLanguage (v : List BranchAct) :
    Feasible recorded [] v ↔ Feasible branchProc .start v :=
  wordProc_feasible_iff _ _ _

private theorem starts : Feasible branchProc .start [.a] :=
  (branch_feasible_iff _).mpr (.inr (.inl rfl))

theorem noPlan (g : JumpReading.modulus m n = 4) (room : ¬ (n:Int) ∣ 4)
    (ne : e.src ≠ e.dst) (offer : Abstain.HasOffer e pool)
    (lost : ¬ Signal.Enough m n e past pool mask) (k : Nat) :
    ¬ By (emit past rescue) m n e a pool mask sites branchProc .start [.a] k := by
  rintro ⟨u,_,can,works⟩
  have dead : Trace branchProc .start [.a] .deadA := .cons (m := BranchState.deadA) trivial (.nil _)
  have run := can _ _ dead (fun _ => rfl)
  cases u with
  | cons act u =>
    obtain ⟨v,h⟩ := run.1
    cases act <;> cases v <;> cases h
  | nil =>
    let L := Reopen.extend (histories (emit past rescue) branchProc .start [.a]) []
    have p : L past := by
      refine ⟨_,present (emit past rescue) starts,?_⟩
      simp only [List.flatMap_cons,List.flatMap_nil,emit,List.append_nil]
    have exactRule : Abstain.Exact m n e pool mask L :=
      ⟨_,works (fun _ => past) (fun _ _ => p)⟩
    exact lost (Abstain.necessary m n e g room ne offer p exactRule)

theorem oneStep (g : JumpReading.modulus m n = 4) (room : ¬ (n:Int) ∣ 4)
    (ne : e.src ≠ e.dst) (ha : a ∈ pool) (dst : a.dst = e.dst)
    (cover : Trial.Covered m pool mask sites)
    (works : Signal.Enough m n e (past ++ rescue) pool mask) :
    By (emit past rescue) m n e a pool mask sites recorded [] [.a] 1 := by
  have graph (v : List BranchAct) : Feasible recorded [] v ↔ Spells recorded [] branchNet.prec v :=
    (sameLanguage v).trans ((branchNet_spells v).trans (wordProc_spells_iff _ _ _ v).symm)
  apply (byIff (emit past rescue) m n e a pool mask sites branchNet_localOrder graph
    (wordProc_uniform _ _) [.a] ((sameLanguage _).mpr starts) 1 g room ne cover ha dst).mpr
  refine ⟨[.b],Nat.le_refl _,(graph _).mp ((sameLanguage _).mpr
    ((branch_feasible_iff _).mpr (.inr (.inr rfl)))),?_⟩
  simp only [List.flatMap_cons,List.flatMap_nil,emit,List.append_nil]
  rw [← Reopen.afterIff]
  rw [Signal.Enough,g] at works
  exact works

/-! A nonempty instance. The entry 0 → 1 is followed by 4 → 1.
One branch may do 0 → 1 again. Only 2 → 1 and 3 → 1 are on offer
for the decision. Changing the fourth source changes the answer. -/

private def line (_ _ : Nat) := True
private def send (i : Nat) : Edge line := ⟨i,1,trivial⟩
private def candidates : Word line := [send 2,send 3]
private def scope (i : Nat) : Int := if i = 1 ∨ i = 4 then 2 else 1
private def sitesSeen := [2,3,1,4]
private def move := emit [send 4] [send 0]
private def task {S : Type} (p : Process S BranchAct) (s : S) (k : Nat) :=
  By move 2 8 (send 0) (send 2) candidates scope sitesSeen p s [.a] k

#guard Reopen.due [send 0,send 4] 1 (Signal.available 2 candidates scope) == [0]
#guard Reopen.due [send 0,send 4,send 0] 1 (Signal.available 2 candidates scope) == []

private theorem before : ¬ Signal.Enough 2 8 (send 0) [send 4] candidates scope :=
  fun h => (show ¬ JumpReading.modulus 2 8 ∣
    coeff [send 0,send 4] 1 0 1 * Signal.available 2 candidates scope 0 by decide) (h 0)

private theorem covered : Trial.Covered 2 candidates scope sitesSeen := by
  apply Trial.listed 2 candidates scope [1,4]
  intro i h
  rw [scope,if_neg]
  exact fun q => h (List.mem_cons.mpr (q.imp_right List.mem_singleton.mpr))

private theorem after : Signal.Enough 2 8 (send 0) [send 4,send 0] candidates scope := by
  change Fits [send 0,send 4,send 0] 1 1 4 (Signal.available 2 candidates scope)
  rw [Marks.criterion]
  intro i h
  have ne := h.resolve_right (fun x => x (by decide))
  change (List.count i [1,0,1,0] : Nat) % 2 = 0
  by_cases eq : i = 0
  · subst i; decide
  · simp [Ne.symm ne,Ne.symm eq]

/-- Every finite action word has the same feasibility status in the
two processes (sameLanguage). Even unlimited time fails to repair
the lost experiment on one of them. -/
theorem differentFutures :
    task recorded [] 1 ∧ ∀ k, ¬ task branchProc .start k :=
  ⟨oneStep 2 8 (send 0) (send 2) candidates scope sitesSeen [send 4] [send 0]
      rfl (by decide) (by decide) (.head _) rfl covered after,
    noPlan 2 8 (send 0) (send 2) candidates scope sitesSeen [send 4] [send 0]
      rfl (by decide) (by decide) ⟨_,.head _,rfl⟩ before⟩

/-- Even in the process with a learned exact decision the old value
modulo four need not be recoverable. -/
theorem stillUnknown :
    ¬ Retained 2 8 (send 0) [send 4,send 0] (Signal.available 2 candidates scope) := by
  rw [visibleReadsIff _ _ (by decide) _ (by decide),complete]
  exact fun h => (show ¬ JumpReading.modulus 2 8 ∣
    weight [send 0,send 4,send 0] 1 1 * Signal.available 2 candidates scope 1 by decide) (h 1)

private def respond (third fourth : Int) :=
  let x (i : Nat) : Int := if i = 0 then 1 else if i = 3 then third else if i = 4 then fourth else 0
  let z := run [send 0,send 4,send 0] x
  let log := Trial.book (send 0) (send 2) sitesSeen (fun _ => [send 4,send 0])
  (Trial.choose (send 0) (send 2) 2 8 sitesSeen log
    (Signal.readout 2 candidates scope z)).map Edge.src

#guard respond 1 0 == some 2
#guard respond 1 1 == some 3
#guard respond 0 1 == none

#print axioms sameLanguage
#print axioms noPlan
#print axioms oneStep
#print axioms differentFutures
#print axioms stillUnknown

end SecondChance
