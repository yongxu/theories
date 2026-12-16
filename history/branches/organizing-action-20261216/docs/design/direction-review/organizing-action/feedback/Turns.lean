import LiveCode

/-! For a given word, which initial balances produce a repeat
among the live signs? Each turn can name one such balance. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord

def unit (b : Bool) : Int := if b then 1 else -1
def back (b : Bool) (z : Int) := -(z + unit b)

def targets : List Bool → List Int
  | [] => []
  | b::xs =>
    (if xs.head? = some b then [-unit b] else []) ++ (targets xs).map (back b)

theorem step_target (y : Int) (b : Bool) (xs : List Bool) :
    y ∈ targets (b::xs) ↔
    (xs.head? = some b ∧ y = -unit b) ∨ back b y ∈ targets xs := by
  have tail : y ∈ (targets xs).map (back b) ↔ back b y ∈ targets xs := by
    rw [List.mem_map]
    constructor
    · rintro ⟨z,inList,rfl⟩
      rwa [show back b (back b z) = z by unfold back; omega]
    · intro yes; exact ⟨back b y,yes,by unfold back; omega⟩
  rw [targets,List.mem_append,tail]
  split <;> simp_all

theorem head_repeat (a : Bool) (xs : List Bool) :
    listen none (a::xs) = none ↔ xs.head? ≠ some a ∧ listen none xs = none := by
  cases xs with
  | nil => simp [listen]
  | cons b xs =>
    by_cases same : a = b
    · simp [same,listen]
    · simp [listen,same,Ne.symm same]

theorem same_sign (h : H) (b a : Bool) (first : port h = some a) (xs : List Bool) :
    (voices (hit h b) xs).head? = some a ↔
      xs.head? = some b ∧ outside h = -unit b := by
  rw [read_outside] at first
  cases xs with
  | nil =>
    change ([port (hit h b)].filterMap id).head? = some a ↔ _
    rw [read_outside,hit_outside]
    unfold sign at *
    cases b <;> simp only [Bool.false_eq_true,if_false,if_true] at * <;>
      split at first <;> try split at first
    all_goals first | contradiction | cases first
    all_goals repeat' first | omega | split | decide | simp
  | cons c xs =>
    rw [first_live,read_outside,hit_outside]
    unfold unit sign at *
    cases b <;> simp only [Bool.false_eq_true,if_false,if_true] at * <;>
      split at first <;> try split at first
    all_goals first | contradiction | cases first
    all_goals cases c <;> repeat' first | omega | split | decide | simp

theorem hears (h : H) (xs : List Bool) :
    listen none (voices h xs) = none ↔ outside h ∉ targets xs := by
  induction xs generalizing h with
  | nil =>
    change listen none ([port h].filterMap id) = none ↔ _
    cases port h <;> simp [targets,listen]
  | cons b xs ih =>
    have eq : back b (outside h) = outside (hit h b) := by rw [hit_outside]; rfl
    rw [voice_cons,step_target,eq]
    cases first : port h with
    | none =>
      have ne : outside h ≠ -unit b := by
        rw [read_outside,sign_none] at first
        rw [first]; cases b <;> decide
      simp [ih,ne]
    | some a =>
      dsimp only
      rw [head_repeat,Ne,same_sign h b a first,ih,not_or]

/-- Every balance named by a turn must reach silence somewhere
along the word. -/
theorem reaches (h : H) (xs : List Bool) (inList : outside h ∈ targets xs) :
    ∃ u v : List Bool, xs = u++v ∧ v ≠ [] ∧ outside (walk h u) = 0 := by
  induction xs generalizing h with
  | nil => contradiction
  | cons b xs ih =>
    rcases (step_target _ _ _).mp inList with ⟨after,y⟩|later
    · refine ⟨[b],xs,rfl,by intro z; rw [z] at after; contradiction,?_⟩
      change outside (hit h b) = _
      rw [hit_outside,y]; unfold unit; omega
    · have inside : outside (hit h b) ∈ targets xs := by rw [hit_outside]; exact later
      obtain ⟨u,v,eq,ne,z⟩ := ih _ inside
      exact ⟨b::u,v,by rw [List.cons_append,eq],ne,z⟩

end Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord
