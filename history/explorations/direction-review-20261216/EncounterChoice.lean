import EncounterRenewal
import WenBridges.ExactSummaryIffFibers

/-!
# From two encounters to a choice across private names

A and C keep their own port names. B may relabel both ports between
encounters. They hand over local evidence before A announces a choice.
Exactly one physical supply can fail. There is no third supply or shared
upstream outage in this question.
-/

namespace EncounterChoice

open Dao.Core.LocalRegeneration Dao.Core.Observation EncounterTrace EncounterRenewal
open WenBridges.ExactSummaryIffFibers (daoFromWen)

structure Scene where
  a : Bool
  b₁ : Bool
  b₂ : Bool
  c : Bool
  first : Bool
  last : Bool

/-- A port convention is an involution on the two names. Only the evaluator
sees the convention or the real sources. -/
def port (name source : Bool) := name ^^ source

def logbook (h : Scene) :=
  (port h.a h.first, port h.b₁ h.first, port h.b₂ h.last, port h.c h.last)

/-- A report can be assembled from two local names and one central reading.
The line index routes the encounter, never appearing in the report. -/
structure Report where
  left : Bool
  right : Bool
  marked : Bool

def report (phaseAt : Bool → Bool) (past : List (Option Bool)) (h : Scene) : Report :=
  ⟨(logbook h).1, (logbook h).2.2.2, signal phaseAt h.first past h.last⟩

def summarize (r : Report) := r.left ^^ r.right ^^ (!r.marked)
def reply (summary choice : Bool) := !(choice ^^ summary)

/-- Either party remaining supplied is enough for this one event. -/
def covered (h : Scene) (x y : Bool) : Prop :=
  ∀ lost : Bool, port h.a x ≠ lost ∨ port h.c y ≠ lost

private theorem splitSupply (u v : Bool) :
    (∀ lost, u ≠ lost ∨ v ≠ lost) ↔ u ≠ v := by
  constructor
  · intro all eq
    exact (all v).elim (fun bad => bad eq) (fun bad => bad rfl)
  · intro diff lost
    cases u <;> cases v <;> cases lost <;> first
      | exact Or.inl (fun h => Bool.noConfusion h)
      | exact Or.inr (fun h => Bool.noConfusion h)
      | exact False.elim (diff rfl)

theorem choiceIff (h : Scene) (x y : Bool) :
    covered h x y ↔ y = reply (h.a ^^ h.c) x := by
  apply (splitSupply _ _).trans
  cases h.a <;> cases h.c <;> cases x <;> cases y <;> decide

variable (phaseAt : Bool → Bool) (past : List (Option Bool))

def message (h : Scene) := summarize (report phaseAt past h)

theorem readRelation (h : Scene) :
    message phaseAt past h = (h.a ^^ h.c) := by
  unfold message summarize report logbook
  rw [recurrent]
  cases h.a <;> cases h.c <;> cases h.first <;> cases h.last <;> rfl

/-- The protocol provides an answer for *either* later request, and no other
answer survives every single-source loss. -/
theorem act (h : Scene) (x y : Bool) :
    covered h x y ↔ y = reply (message phaseAt past h) x := by
  rw [readRelation]
  exact choiceIff h x y

/-- Same local names at both events, even for B, with opposite actions required. -/
def twin (z : Bool) : Scene := ⟨false,false,z,z,false,z⟩

theorem collision :
    logbook (twin false) = logbook (twin true) ∧
    (∀ p n, central (before p true n) = central (before p false n)) ∧
    ∀ x y, covered (twin false) x y ↔ ¬ covered (twin true) x y := by
  refine ⟨rfl,hidden,?_⟩
  intro x y
  refine (choiceIff _ _ _).trans (Iff.trans ?_ (not_congr (choiceIff _ _ _).symm))
  cases x <;> cases y <;> decide

/-- Even an arbitrary record keeping the passive snapshots pointwise cannot
resolve the collision. The lines can start in the same phase. -/
abbrev Diary := Bool × Bool × Bool × Bool

theorem noPassive {Q : Type} (p : Bool) (save : Scene → Q)
    (only : ∀ h k, (logbook h : Diary) = logbook k →
      (∀ n, central (before p (h.last == h.first) n) =
        central (before p (k.last == k.first) n)) → save h = save k)
    (choose : Q → Bool → Bool) (x : Bool) :
    ¬ ∀ h, covered h x (choose (save h) x) := by
  intro ok
  have eq := only (twin false) (twin true) collision.1 (hidden p)
  have l := ok (twin false)
  rw [eq] at l
  exact (collision.2.2 _ _).mp l (ok (twin true))

/-- In the repeated-source twin, filling in the hidden light before the
second encounter falsifies the usual inference. The port names stay fixed. -/
theorem mistaken (p : Bool) (wait lag : Nat) (x : Bool) :
    let bit := register (evolve (hit (mend (advance (!p) wait) (before p true wait))) lag)
    ¬ covered (twin false) x (reply (summarize ⟨false,false,bit⟩) x) := by
  dsimp only
  rw [erased]
  apply (not_congr (choiceIff _ _ _)).mpr
  cases x <;> decide

def question (pair : Bool × Bool) (h : Scene) := covered h pair.1 pair.2

/-- Apply the exported Wen law to every proposed choice, including ones
the protocol would reject. Only equality of answers, not of words, matters. -/
theorem summaryIff {Q : Type} (say : Scene → Q) :
    ExactSummary question say ↔
      ∀ h k, say h = say k → message phaseAt past h = message phaseAt past k := by
  refine (daoFromWen _ _ _ question say).trans ?_
  constructor
  · intro e h k same
    have a := e h k same (false, reply (message phaseAt past h) false)
    have r := (act phaseAt past k _ _).mp (a.mp ((act phaseAt past h _ _).mpr rfl))
    cases u : message phaseAt past h <;> cases v : message phaseAt past k <;>
      rw [u,v] at r <;> first | rfl | exact Bool.noConfusion r
  · intro e h k same pair
    unfold question
    refine (act phaseAt past h _ _).trans (Iff.trans ?_ (act phaseAt past k _ _).symm)
    rw [e h k same]

theorem exactMessage : ExactSummary question (message phaseAt past) :=
  (summaryIff phaseAt past _).mpr (fun _ _ h => h)

/-- One bit is enough. Every exact bit is this one up to interchanging its
two names. This says nothing about which algorithm produced it. -/
theorem onlyBit (say : Scene → Bool) (good : ExactSummary question say) :
    ∃ flip : Bool, ∀ h, say h = (message phaseAt past h ^^ flip) := by
  have respects := (summaryIff phaseAt past _).mp good
  have rel (h k : Scene) (e : say h = say k) : (h.a ^^ h.c) = (k.a ^^ k.c) := by
    rw [← readRelation phaseAt past,← readRelation phaseAt past k]
    exact respects h k e
  have diff : say (twin false) ≠ say (twin true) :=
    fun e => Bool.noConfusion (rel _ _ e)
  refine ⟨say (twin false),?_⟩
  intro h
  rw [readRelation]
  have a := rel h (twin false)
  have b := rel h (twin true)
  change say h = say (twin false) → (h.a ^^ h.c) = false at a
  change say h = say (twin true) → (h.a ^^ h.c) = true at b
  cases u : say (twin false) <;> cases v : say (twin true) <;> cases w : say h <;>
    rw [u,v] at diff <;> rw [w,u] at a <;> rw [w,v] at b <;>
    first | exact False.elim (diff rfl) | rw [a rfl]; rfl | rw [b rfl]; rfl

open Lean in
run_cmd do
  let deps := WenBridges.Guard.reach (← getEnv) ``onlyBit
  unless deps.contains ``WenCone.exact_summary_iff_fibers.DaoliKernelV2Export.exact_summary_iff_fibers &&
      deps.contains ``EncounterRenewal.recurrent && deps.contains ``EncounterTrace.strikes do
    throwError "Missing the Wen law or the causal source of the reading"

#print axioms choiceIff
#print axioms readRelation
#print axioms act
#print axioms collision
#print axioms noPassive
#print axioms mistaken
#print axioms summaryIff
#print axioms exactMessage
#print axioms onlyBit

end EncounterChoice
