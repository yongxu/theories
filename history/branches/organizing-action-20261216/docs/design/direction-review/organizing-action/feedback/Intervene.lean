import CarryWork

/-! Change when the same receiver service occurs. The later participant
commits to an equal-sized last job before the joint work begins. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback
variable {w : Work}

def Window.heard (q : Window w) (i : Nat) (d : H) :=
  whole q.desk.ear (q.early i) d

def Window.resume (q : Window w) (i : Nat) (d : H) :=
  restDesk (visit d (q.begin i))

theorem Window.resumed (q : Window w) (i : Nat) (d : H) :
    Ready (q.resume i d) (size w.u) ∧ (q.resume i d).extra = q.desk.extra :=
  visit_pages d (q.begin i) (size w.u) q.prev q.next (by have := w.odd; omega)

def Window.use (q : Window w) (i : Nat) (d : H)
    (writer : List (Option Bool) → H) : Desk :=
  together w (q.resume i d) d (writer (q.heard i d))

/-- Receiver corrections through the visit, new writer's recorded events,
size of its last job, and extra handoff service. All exclude corrections
*after* the joint task, which are the outcome of interest. -/
theorem Window.bill (q : Window w) (i : Nat) (d : H) :
    q.early i + size (visit d (q.begin i)).ear = size q.desk.ear ∧
    (draft w (q.heard i d)).length = 2 + size q.desk.ear + size w.u ∧
    size (draft w (q.heard i d)) = size w.u ∧
    (q.use i d (draft w)).extra = q.desk.extra ∧
    Ready (restDesk (q.use i d (draft w))) (size w.u) := by
  have z := q.resumed i d
  have len : (q.heard i d).length = 2 + size q.desk.ear :=
    whole_length _ _ (Nat.min_le_right ..) d
  have t := before z.1 w.short 0 (wire d)
  have finished (h : H) : outside (drain h (size h)) = 0 := by
    rw [← sign_none,← read_outside,silent,drain_size,Nat.sub_self]
  refine ⟨q.same_cost i d, by rw [(draft_cost ..).1,len],(draft_cost ..).2,?_⟩
  simp only [use,together,episode,Ready,restDesk,finished,payment,(fields ..).1,
    (fields ..).2,t.1,t.2.1,t.2.2,z.2,(draft_cost ..).2,Nat.zero_min,Nat.add_zero,
    Nat.sub_zero,Nat.sub_self,Nat.zero_add,and_self]

/-- This includes writers with arbitrary memory and computation on
the complete port history, including before the two unit jobs. -/
def Window.works (q : Window w) (i : Nat) (writer : List (Option Bool) → H) :=
  ∀ d, size (writer (q.heard i d)) = size w.u ∧ size (q.use i d writer).ear = 0

theorem Window.cannot (q : Window w) (i : Nat) (writer : List (Option Bool) → H)
    (yes : q.works i writer) : size q.desk.ear ≤ i+1 := by
  have e (d : H) : port (writer (q.heard i d)) = some (!wire d) := by
    have r := (yes d).2
    rw [use,first_use w _ (q.resumed i d).1 d _ (yes d).1] at r
    split at r
    · assumption
    · contradiction
  by_cases late : i+1 < size q.desk.ear
  · have eq : q.heard i [] = q.heard i [quiet] :=
      identical _ _ (by unfold early; omega) _ _
    have f := e []
    rw [eq,e] at f
    exact False.elim ((by decide : some (!wire [quiet]) ≠ some (!wire [])) f)
  · omega

theorem Window.when (q : Window w) (i : Nat) :
    q.works i (draft w) ↔ size q.desk.ear ≤ i+1 := by
  refine ⟨fun e => q.cannot i _ e, ?_⟩
  intro low d
  have size_eq := (draft_cost w (q.heard i d)).2
  refine ⟨size_eq,?_⟩
  rw [use,first_use w _ (q.resumed i d).1 d _ size_eq,heard,early,
    draft_sign _ _ _ (Nat.min_le_right ..) (by omega),if_pos rfl]

theorem Window.exact (q : Window w) (i : Nat) :
    (∃ writer, q.works i writer) ↔ q.works i (draft w) :=
  ⟨fun ⟨_,e⟩ => (q.when i).mpr (q.cannot i _ e),fun e => ⟨_,e⟩⟩

theorem Fork.access (w : Work) (late : Bool) (i : Nat) :
    (∃ writer, (window w late).works i writer) ↔ late = true ∨ 0 < i := by
  rw [Window.exact,Window.when,← Window.possible,← Window.optimal,opportunity]

end Organizing.Ports.Drafts.Feedback
