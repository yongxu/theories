import TheMissedInterval
import ThroughTheSecondContact

/-! Three contacts are sufficient for an ambiguity that survives
even a complete sequence of observations local to x. No difference
can be detected by comparing the two outer scenes. -/
namespace Composite.Ties.Return.Gap
open Finset Equiv Composite.Possibility.Four Interval

def other : Call G := (U,L)
def last : Call G := (U,T)
def alive : Scene G := ⟨s₄.here.erase T,{(X,U),(J,L)},{other},∅,∅⟩
def gone : Scene G := ⟨s₄.here.erase J,{(X,U),(U,L)},{e},∅,∅⟩
def afterA := bare s₄.here (insert other alive.parents)
def afterB := bare s₄.here (insert e gone.parents)
def endAt : Scene G := ⟨s₄.here.erase L,{(X,U)},{last},∅,∅⟩
def through : Script G := [other,other,last]
def interrupted : Script G := [e,e,last]

def record (s : Scene G) (e : Call G) (t : Scene G) :=
  enabled s.here e.1 e.2 ∧ Visible (asScene (net s)) e ∧ act s e = t

theorem setup : Planted (Ties.start init) [(U,L),(X,T),(X,U),(J,L)] s₄ := by
  have a : Planted (Ties.start init) [(U,L)] s₁ :=
    add_one (e := (U,L)) (p := ∅) (by decide) (by decide) (by decide)
  have b : Planted s₁ [(X,T)] s₂ :=
    add_one (e := (X,T)) (p := s₁.parents) (by decide) rfl (by decide)
  have c : Planted s₂ [(X,U)] s₃ :=
    add_one (e := (X,U)) (p := s₂.parents) (by decide) rfl (by decide)
  have d : Planted s₃ [(J,L)] s₄ :=
    add_one (e := (J,L)) (p := s₃.parents) (by decide) rfl (by decide)
  exact ((a.more b).more c).more d

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1200000 in
theorem legal :
    record s₄ other alive ∧ record alive other afterA ∧ record afterA last endAt ∧
    record s₄ e gone ∧ record gone e afterB ∧ record afterB last endAt := by
  simp only [record,scene_eq]
  repeat' first | apply And.intro | decide

theorem endpoints :
    sceneAfter s₄ through = endAt ∧ sceneAfter s₄ interrupted = endAt := by
  obtain ⟨u,v,w,x,y,z⟩ := legal
  simp only [through,interrupted,sceneAfter,u.2.2,v.2.2,w.2.2,x.2.2,y.2.2,z.2.2,and_self]

theorem idle_and_available :
    Idle X through ∧ Idle X interrupted ∧ Idle J through ∧ Idle J interrupted ∧
    Supported endAt X ∧ J ∈ endAt.here ∧ Unattached endAt J := by
  have m : ¬touches X other ∧ ¬touches X e ∧ ¬touches X last ∧
      ¬touches J other ∧ ¬touches J e ∧ ¬touches J last := by decide
  obtain ⟨a,b,c,d,y,z⟩ := m
  refine ⟨?_,?_,?_,?_,⟨(X,U),by decide,.inl rfl⟩,by decide,?_⟩
  · simp [Idle,through,a,c]
  · simp [Idle,interrupted,b,c]
  · simp [Idle,through,d,z]
  · simp [Idle,interrupted,y,z]
  · intro f k; obtain rfl := mem_singleton.mp k;decide

def views (k : G) (s : Scene G) : Script G → List (Scene G)
  | [] => [view s {k}]
  | f::l => view s {k}::views k (act s f) l

set_option maxRecDepth 3000 in
theorem local_history : views X s₄ through = views X s₄ interrupted := by
  obtain ⟨u,v,w,x,y,z⟩ := legal
  have a : view alive {X} = view gone {X} := by
    rw [scene_eq];repeat' first | apply And.intro | decide
  have b : view afterA {X} = view afterB {X} := by
    rw [scene_eq];repeat' first | apply And.intro | decide
  simp only [views,through,interrupted,u.2.2,v.2.2,w.2.2,x.2.2,y.2.2,z.2.2,a,b]

theorem saw_at_some_time :
    Occurred X J (X,J) s₄ through ∧ ¬Occurred X J (X,J) s₄ interrupted ∧
    Matched s₄ endAt X J (X,J) := by
  obtain ⟨_,_,_,u,v,w⟩ := legal
  have a : (J,(X,J)) ∈ sends s₄ alive (participated other) X ∧ gets s₄ alive J := by decide
  have b : ¬gets s₄ gone J := by decide
  have c : (J,(X,J)) ∉ sends gone afterB (participated e) X := by decide
  have d : (J,(X,J)) ∉ sends afterB endAt (participated last) X := by decide
  refine ⟨.inl (by rw [AtStep,legal.1.2.2]; exact a),?_,?_⟩
  · simp only [interrupted,Occurred,AtStep,u.2.2,v.2.2,w.2.2,b,c,d]
    tauto
  · unfold Matched; decide

theorem no_reconstruction
    (judge : Scene G → Scene G → List (Scene G) → Prop) :
    let check := fun l => judge s₄ (sceneAfter s₄ l) (views X s₄ l)
    ¬ ((check through ↔ Occurred X J (X,J) s₄ through) ∧
      (check interrupted ↔ Occurred X J (X,J) s₄ interrupted)) := by
  dsimp only
  rw [endpoints.1,endpoints.2,local_history]
  rintro ⟨a,b⟩
  exact saw_at_some_time.2.1 (b.mp (a.mpr saw_at_some_time.1))

end Composite.Ties.Return.Gap
