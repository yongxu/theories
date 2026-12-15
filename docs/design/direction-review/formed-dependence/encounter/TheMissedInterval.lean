import HowLittleWasNeeded
import OneEncounter

/-! Two consecutive real contacts. The lost child returns under
the very same name, while neither step authorized a response.
Comparing the outer records would deliver two spurious requests. -/
namespace Composite.Ties.Return.Gap
open Finset Equiv Composite.Possibility.Four

def U : G := Y
def T : G := swap 1 3
def L : G := U*T
def J : G := X*T
def A : G := X*U
def B : G := J*L
def D : G := T*X
def e : Call G := (A,L)
def init : State G := {X,U,L}

def s₁ := bare (insert T init) {(U,L)}
def s₂ := bare (insert J s₁.here) (insert (X,T) s₁.parents)
def s₃ := bare (insert A s₂.here) (insert (X,U) s₂.parents)
def s₄ := bare (insert B s₃.here) (insert (J,L) s₃.parents)
def prior := bare (insert D s₄.here) (insert (T,X) s₄.parents)
def between : Scene G := ⟨prior.here.erase J,{(T,X),(X,U),(U,L)},{e},∅,∅⟩
def following := bare prior.here (insert e between.parents)

def prefixWord : Script G := [(U,L),(X,T),(X,U),(J,L),(T,X)]

theorem steps : Planted (Ties.start init) prefixWord prior := by
  have a : Planted (Ties.start init) [(U,L)] s₁ :=
    add_one (e := (U,L)) (p := ∅) (by decide) (by decide) (by decide)
  have b : Planted s₁ [(X,T)] s₂ :=
    add_one (e := (X,T)) (p := s₁.parents) (by decide) rfl (by decide)
  have c : Planted s₂ [(X,U)] s₃ :=
    add_one (e := (X,U)) (p := s₂.parents) (by decide) rfl (by decide)
  have d : Planted s₃ [(J,L)] s₄ :=
    add_one (e := (J,L)) (p := s₃.parents) (by decide) rfl (by decide)
  have z : Planted s₄ [(T,X)] prior :=
    add_one (e := (T,X)) (p := s₄.parents) (by decide) rfl (by decide)
  exact (((a.more b).more c).more d).more z

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1000000 in
theorem first : enabled prior.here e.1 e.2 ∧ Visible prior e ∧
    act prior e = between ∧ offered false prior e = ∅ := by
  simp only [scene_eq]
  constructor
  · decide
  constructor
  · decide
  constructor
  · exact ⟨by decide,by decide,by decide,by decide,by decide⟩
  · decide

theorem second :
    enabled between.here e.1 e.2 ∧ child e ∉ between.here ∧ act between e = following := by
  have a : enabled between.here e.1 e.2 := by decide
  have b : child e ∉ between.here := by decide
  refine ⟨a,b,?_⟩
  have m : child e = J := by decide
  rw [act,if_pos a,if_neg b]
  simp [born,between,following,bare,m,insert_erase (show J ∈ prior.here by decide)]

theorem all_quiet :
    prepareNet (init,∅) prefixWord (net prior) ∧
    react (net prior) e = (net between,∅) ∧
    react (net between) e = (net following,∅) ∧
    J ∈ prior.here ∧ J ∉ between.here ∧ J ∈ following.here := by
  obtain ⟨p,u⟩ := (steps.external rfl rfl false).local_path (from_empty _ [])
  have z : Made between := first.2.2.1 ▸ u.after e
  have h : Visible (asScene (net prior)) e := first.2.1
  have n : Visible (asScene (net between)) e := fun _ k => (second.2.1 k).elim
  have m : departing false prior e = ∅ := by simp [departing,first.2.2.2]
  rw [u.direct h,z.direct n,first.2.2.1,second.2.2,m,no_birth_trigger false second.2.1]
  exact ⟨p,rfl,rfl,by decide,by decide,by decide⟩

theorem gap :
    (X,J) ∈ deliveries prior following (participated e) ∧
    (J,T) ∈ deliveries prior following (participated e) ∧
    participated e X = false ∧ participated e T = false ∧ participated e J = false := by
  rw [delivery_iff,delivery_iff]
  exact ⟨⟨X,by decide,J,by decide,by decide⟩,⟨T,by decide,J,by decide,by decide⟩,
    by decide,by decide,by decide⟩

set_option maxRecDepth 3000 in
theorem actual_cost :
    enabled following.here X J ∧ enabled following.here J T ∧
    child (X,J) = T ∧ child (J,T) = X ∧
    T ∈ following.here ∧ X ∈ following.here ∧
    T ∉ (change (net following) (X,J)).1 ∧
    X ∉ (change (net following) (J,T)).1 := by
  have x : enabled following.here X J := by decide
  have y : enabled following.here J T := by decide
  have b : child (X,J) = T := by decide
  have c : child (J,T) = X := by decide
  have u : T ∈ one (asScene (net following)) (X,J) := by decide
  have t : X ∈ one (asScene (net following)) (J,T) := by decide
  exact ⟨x,y,b,c,by decide,by decide,
    by simp only [change,show (net following).1 = following.here from rfl,x,b,u,if_true,notMem_erase,not_false_eq_true],
    by simp only [change,show (net following).1 = following.here from rfl,y,c,t,if_true,notMem_erase,not_false_eq_true]⟩

end Composite.Ties.Return.Gap
