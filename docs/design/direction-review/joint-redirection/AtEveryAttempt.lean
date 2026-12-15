import FewerCalls

/-! Reliability throughout an interval is checked against actual actions, not against participants' estimates of who else may act. -/
set_option autoImplicit false
namespace Composite.Ties.Returns
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}
    {w : State H} {x : H} {l : Script H} {r : List H}

variable {b : Notes H} {f : Call H} {c : Finset (Call H)} {m : State H}

/-- The contacts that could still give a withdrawal must have results
in m. They must not remove the bearer of any outstanding contact. -/
def separated (c : Finset (Call H)) (m : State H) :=
  ∀ x ∈ m, ∀ g ∈ c, ¬ touches x g

def mayLose (s : Scene H) (c : Finset (Call H)) (m : State H) :=
  ∀ f ∈ c, child f ∈ s.here → child f ∈ m

instance (c : Finset (Call H)) (m : State H) : Decidable (separated c m) := by
  unfold separated;infer_instance

instance (s : Scene H) (c : Finset (Call H)) (m : State H) : Decidable (mayLose s c m) := by
  unfold mayLose;infer_instance

theorem spendOld (h : Ready s e) (g : e ∈ c) (v : single c)
    (ok : mayLose s c m) : mayLose (act s e) (spend s c e) m := by
  intro p u b
  have prior := fewer s c e u
  by_cases eq : child p = child e
  · have same := v p prior e g eq
    subst p
    by_cases y : child e ∈ s.here
    · exact ok _ g y
    rw [spend,if_neg y] at u
    exact (notMem_erase _ _ u).elim
  rw [matter,step,if_pos h.2] at b
  exact ok _ prior ((other _ eq).mp b)

theorem noParticipantsLost (h : separated c m) (s : Scene H) (e : Call H) :
    separated (spend s c e) m := fun x p f b => h x p f (fewer s c e b)

def readThrough (s : Scene H) (b : Notes H) : Script H → Prop
  | [] => True
  | e::l => (readPair b e ↔ child e ∈ s.here) ∧
    readThrough (act s e) (revise b s e (act s e)) l

theorem alwaysRight (h : within s c l) (sound : Sound s) (v : supported s b c)
    (risky : mayLose s c m) (safe : separated c m) : readThrough s b l := by
  induction l generalizing s b c with
  | nil => trivial
  | cons f l ih =>
    obtain ⟨fire,go,rest⟩ := h
    have old : f ∈ spend s c f → child f ∈ s.here := by
      rw [spend];split
      next y => exact fun _ => y
      exact fun z => (notMem_erase _ _ z).elim
    have v' := v.update sound fire go (fewer _ _ _) old
      (fun p => noParticipantsLost safe s f _ (risky f go p))
    exact ⟨v.now fire go,ih rest (live_act sound f) v' (spendOld fire go v.same risky)
      (noParticipantsLost safe s f)⟩

def actOnRecord (s : Scene H) (b : Notes H) (e : Call H) :=
  if readPair b e then cut s e else born s e

def useRecords (s : Scene H) (b : Notes H) : Script H → Scene H × Notes H
  | [] => (s,b)
  | e::l =>
    let t := actOnRecord s b e
    useRecords t (revise b s e t) l

theorem realizes (h : Local s l) (r : readThrough s b l) :
    useRecords s b l = (sceneAfter s l, traceNotes b s l) := by
  induction l generalizing s b with
  | nil => rfl
  | cons e l ih =>
    have eq : actOnRecord s b e = act s e := by
      simp only [actOnRecord,act,if_pos h.1.2,r.1]
    rw [useRecords,eq,sceneAfter,traceNotes,ih h.2 r.2]

end Composite.Ties.Returns
