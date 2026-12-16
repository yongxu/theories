import SlabVerdict

/-! Reflect along a list of marked tracks. Only the order of
events and membership of a track enter the race. No clock times
or spacetime coordinates enter the definitions. -/
namespace Radar.Radiation.Signal
noncomputable section
open Filter Topology Set Maxwell LinearMap Optics.Extra
open scoped ContDiff

variable {X : Type*} {R D : X → X → Prop} {Q M : Set X} {L U : List (Set X)}
  {x y z : X}

def Via (R : X → X → Prop) (M : Set X) (x y : X) := ∃ m ∈ M, R x m ∧ R m y

def Route (R : X → X → Prop) (Q : Set X) : List (Set X) → X → X → Prop
  | [], x, y => R x y
  | M::L, x, y => ∃ b ∈ Q, Via R M x b ∧ Route R Q L b y

def Earlier (R : X → X → Prop) (Q : Set X) (L : List (Set X)) (x : X)
    (U : List (Set X)) (y : X) :=
  ∃ z ∈ Q, Route R Q L x z ∧ ¬ Route R Q U y z

def Tilted (R : X → X → Prop) (Q P B : Set X) (x y : X) :=
  Earlier R Q [B,P] x [B] y ∧ Earlier R Q [P,B] y [P,B,P] x

def Reversed (R : X → X → Prop) (Q P B : Set X) (x y : X) :=
  Earlier R Q [B] y [B,P] x ∧ Earlier R Q [P,B,P] x [P,B] y

def OftenFirst (R : X → X → Prop) (Q : Set X) (F : X → X → Prop) :=
  ∃ z ∈ Q, ∀ x ∈ Q, R x z → ∃ y ∈ Q, F x y

def Rays (D : X → X → Prop) (Q : Set X) : List (Set X) → X → X → Prop
  | [], x, y => x = y
  | M::L, x, y => ∃ b ∈ Q, Via D M x b ∧ Rays D Q L b y

def First (R D : X → X → Prop) (Q : Set X) (L : List (Set X)) (x y : X) :=
  y ∈ Q ∧ Rays D Q L x y ∧ Route R Q L x y ∧ ∀ z ∈ Q, Route R Q L x z → R y z

variable (chain : ∀ {a b c : X}, R a b → R b c → R a c)
include chain

theorem source (a : R x y) (b : Route R Q L y z) : Route R Q L x z := by
  cases L with
  | nil => exact chain a b
  | cons M L =>
    obtain ⟨w,i,⟨m,j,h,k⟩,l⟩ := b
    exact ⟨w,i,⟨m,j,chain a h,k⟩,l⟩

theorem deadline (a : Route R Q L x y) (b : R y z) : Route R Q L x z := by
  induction L generalizing x with
  | nil => exact chain a b
  | cons M L ih =>
    obtain ⟨w,i,h,k⟩ := a
    exact ⟨w,i,h,ih k⟩

omit chain in
theorem starts_first {w : X} (a : First R D Q L x y) (b : First R D Q U z w)
    (i : ¬ R w y) : Earlier R Q L x U z :=
  ⟨y,a.1,a.2.2.1,fun h => i (b.2.2.2 _ a.1 h)⟩

theorem stack {w : X} (h : y ∈ Q) (v : Via R M x y) (d : Via D M x y)
    (k : ∀ z ∈ Q, Via R M x z → R y z) (f : First R D Q L y w) :
    First R D Q (M::L) x w := by
  refine ⟨f.1,⟨y,h,d,f.2.1⟩,⟨y,h,v,f.2.2.1⟩,?_⟩
  rintro z i ⟨a,j,o,p⟩
  exact f.2.2.2 z i (source chain (k a j o) p)

variable (total : ∀ {a b}, a ∈ Q → b ∈ Q → R a b ∨ R b a)
include total

theorem crossing (a : Earlier R Q L x U y) (b : Earlier R Q U z L x)
    (h : R y z) : False := by
  obtain ⟨r,i,t,u⟩ := a
  obtain ⟨s,j,v,n⟩ := b
  rcases total i j with p|p
  · exact n (deadline chain t p)
  exact u (source chain h (deadline chain v p))

variable {P B : Set X}

theorem reverse_excluded (a : Tilted R Q P B x y) (b : Reversed R Q P B x z)
    (i : y ∈ Q) (j : z ∈ Q) : False := by
  rcases total i j with h|h
  · exact crossing (R := R) (Q := Q) chain total a.1 b.1 h
  exact crossing (R := R) (Q := Q) chain total b.2 a.2 h

theorem unique_order (a : OftenFirst R Q (Tilted R Q P B))
    (b : OftenFirst R Q (Reversed R Q P B)) : False := by
  obtain ⟨r,i,h⟩ := a
  obtain ⟨s,j,k⟩ := b
  have n : ∃ x ∈ Q, R x r ∧ R x s := by
    rcases total i j with f|f
    · exact ⟨r,i,by rcases total i i with u|u <;> exact u,f⟩
    exact ⟨s,j,f,by rcases total j j with u|u <;> exact u⟩
  obtain ⟨x,l,u,v⟩ := n
  obtain ⟨y,m,c⟩ := h _ l u
  obtain ⟨z,o,d⟩ := k _ l v
  exact reverse_excluded (R := R) (Q := Q) chain total c d m o

end
end Radar.Radiation.Signal
