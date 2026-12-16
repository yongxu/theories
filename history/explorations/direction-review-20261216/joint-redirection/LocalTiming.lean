import OneRelay

/-! The last participant is not told the schedule, its length or
whether a message should have arrived. A meeting may go both ways.
The two meeting rules are fixed and use only the two current states. -/
set_option autoImplicit false
namespace InTime.Arrivals.Review.Late
open Spread

inductive Meeting where
  | front
  | back
  deriving DecidableEq, Repr

namespace Online
open Meeting
variable {X Y Z : Type}

def ends : Meeting → Fin 3 × Fin 3
  | front => (0,1)
  | back => (1,2)

def reached (L : List Meeting) : Prop := toDate (L.map ends) access 2 none

def flag : Bool × Bool → Meeting → Bool × Bool
  | (_,k), front => (true,k)
  | (j,_), back => (j,j)

def path (L : List Meeting) := L.foldl flag (false,false)

/-- A test made by the analyst, never by the agents. -/
theorem pathIff (L : List Meeting) :
    toDate (L.map ends) access 0 none ∧
    (toDate (L.map ends) access 1 none ↔ (path L).1 = true) ∧
    (reached L ↔ (path L).2 = true) ∧
    ((path L).2 = true → (path L).1 = true) := by
  induction L using List.reverseRecOn with
  | nil => simp [reached,toDate,path,access]
  | append_singleton L t ih =>
    obtain ⟨first,mid,last,old⟩ := ih
    unfold reached at last ⊢
    unfold toDate path at *
    cases t <;> simp [List.foldl_append,joinAt,ends,flag,first,mid,last]
    exact old

structure Circuit (X Y Z : Type) where
  first : Bool → X
  middle : Bool → Y
  last : Bool → Z
  near : X → Y → X × Y
  far : Y → Z → Y × Z

namespace Circuit
variable (m : Circuit X Y Z)

def initial (o x b : Bool) := (m.first o,m.middle x,m.last b)

def tick (s : X × Y × Z) : Meeting → X × Y × Z
  | front => let p := m.near s.1 s.2.1
             (p.1,p.2,s.2.2)
  | back => let p := m.far s.2.1 s.2.2
            (s.1,p.1,p.2)

def now (o x b : Bool) (L : List Meeting) := L.foldl m.tick (m.initial o x b)
def here (o x b : Bool) (L : List Meeting) := (m.now o x b L).2.2

/-- Before the crossing, changing the first input has no effect
at the last participant. No restriction on reverse communication. -/
theorem cannotTell (o v x b : Bool) (L : List Meeting) :
    ((path L).1 ≠ true → (m.now o x b L).2 = (m.now v x b L).2) ∧
    (¬ reached L → m.here o x b L = m.here v x b L) := by
  simp only [(pathIff L).2.2.1,here]
  induction L using List.reverseRecOn with
  | nil => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | append_singleton L t ih =>
    simp only [path,now,List.foldl_append,List.foldl_cons,List.foldl_nil] at *
    cases t with
    | front => exact ⟨fun h => (h rfl).elim,ih.2⟩
    | back =>
      constructor <;> intro h <;> simp only [tick,ih.1 h]

end Circuit

def answer (o x b : Bool) := o == (x && b)

theorem correct (o x b : Bool) :
    answer o x b = true ↔ question issue (inputs (o,x) b) := by
  rw [response]
  cases o <;> cases x <;> cases b <;> decide

/-- May wait. Every commitment has to be correct. At a prefix
through which the input could travel, a commitment is required. -/
def timely (m : Circuit X Y Z) (emit : Z → Option Bool) : Prop :=
  (∀ o x b L t, emit (m.here o x b L) = some t → t = answer o x b) ∧
  (∀ o x b L, reached L → ∃ t, emit (m.here o x b L) = some t)

/-- Waiting at every other prefix is forced by soundness. -/
theorem exactTime {m : Circuit X Y Z} {emit : Z → Option Bool}
    (h : timely m emit) (o x b : Bool) (L : List Meeting) :
    emit (m.here o x b L) = if (path L).2 then some (answer o x b) else none := by
  split
  · next got =>
      obtain ⟨t,yes⟩ := h.2 o x b L ((pathIff L).2.2.1.mpr got)
      exact yes.trans (congrArg some (h.1 o x b L t yes))
  · next missing =>
      cases e : emit (m.here o x b L) with
      | none => rfl
      | some t =>
        have same := m.cannotTell o (!o) x b L |>.2 (mt (pathIff L).2.2.1.mp missing)
        have a := h.1 o x b L t e
        rw [same] at e
        have eq := a.symm.trans (h.1 (!o) x b L t e)
        cases o <;> cases x <;> cases b <;> contradiction

end Online
end InTime.Arrivals.Review.Late

/-! A finite implementation. The receiver initially holds its own
request. Once it can commit, it overwrites that bit with the answer.
The first component prevents confusing these two uses of one bit. -/
namespace InTime.Arrivals.Review.Late.Online
open Meeting

def localRelay : Circuit Bool (Bool × Option Bool) (Bool × Bool) where
  first := id
  middle x := (x,none)
  last b := (false,b)
  near o y := (o,y.1,some o)
  far y z := (y,match y.2 with
    | none => z
    | some o => if z.1 then z else (true,answer o y.1 z.2))

def report (z : Bool × Bool) := if z.1 then some z.2 else none

def scene (o x b : Bool) (p : Bool × Bool) :=
  (o,(x,if p.1 then some o else none),(p.2,if p.2 then answer o x b else b))

theorem update (o x b : Bool) (p : Bool × Bool) (valid : p.2 = true → p.1 = true)
    (t : Meeting) :
    localRelay.tick (scene o x b p) t = scene o x b (flag p t) := by
  obtain ⟨_|_,_|_⟩ := p <;> cases t <;> first | rfl | exact (Bool.false_ne_true (valid rfl)).elim

theorem runs (o x b : Bool) (L : List Meeting) :
    localRelay.now o x b L = scene o x b (path L) := by
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton L t ih =>
    simp only [Circuit.now,path,List.foldl_append,List.foldl_cons,List.foldl_nil] at ih ⊢
    rw [ih]
    exact update _ _ _ _ (pathIff L).2.2.2 t

theorem atSite (o x b : Bool) (L : List Meeting) :
    report (localRelay.here o x b L) = if (path L).2 then some (answer o x b) else none := by
  rw [Circuit.here,runs]
  cases h : (path L).2 <;> simp [scene,report,h]

theorem meets : timely localRelay report := by
  constructor
  · intro o x b L t h
    rw [atSite] at h
    split at h
    · exact (Option.some.inj h).symm
    contradiction
  intro o x b L received
  exact ⟨answer o x b,by rw [atSite,if_pos ((pathIff L).2.2.1.mp received)]⟩

end InTime.Arrivals.Review.Late.Online
