import UniformChoice

/-!
An action must be chosen before the two possible continuations are
distinguished. Afterwards one can check the actual continuation and
an observation of its outcome. This is a one-decision transition system.
-/
set_option autoImplicit false
namespace JointDecision.Trials
open Intrinsic

universe u v s t
variable {W : Type u} {A : Type v} {S : Type s} {T : Type t}

inductive Point (W : Type u) (A : Type v) where
  | start (w : W)
  | tried (w : W) (a : A) (branch : Bool)

def step (a : A) (x y : Point W A) :=
  ∃ w b, x = .start w ∧ y = .tried w a b

def look (read : W → S) (outcome : W → A → Bool → T) : Point W A → S ⊕ (Bool × T)
  | .start w => .inl (read w)
  | .tried w a b => .inr (b,outcome w a b)

def same (read : W → S) (outcome : W → A → Bool → T) (x y : Point W A) :=
  look read outcome x = look read outcome y

variable {read : W → S} {outcome : W → A → Bool → T} {w w' : W} {a c : A}

theorem equiv (read : W → S) (outcome : W → A → Bool → T) :
    Equivalence (same read outcome) :=
  ⟨fun _ => rfl,fun h => Eq.symm h,fun h g => Eq.trans h g⟩

theorem matchTrial :
    (∀ ⦃z⦄, step c (.start w') z → ∃ y, step a (.start w) y ∧ same read outcome y z) ↔
    outcome w a = outcome w' c := by
  constructor
  · intro h
    funext b
    obtain ⟨_,⟨u,d,eq,rfl⟩,obs⟩ := h (z := .tried w' c b) ⟨w',b,rfl,rfl⟩
    obtain rfl := Point.start.inj eq
    obtain ⟨rfl,s⟩ := Prod.mk.inj (Sum.inr.inj obs)
    exact s
  rintro e z ⟨u,b,eq,rfl⟩
  obtain rfl := Point.start.inj eq
  exact ⟨.tried w a b,⟨w,b,rfl,rfl⟩,congrArg (fun res : Bool → T => (Sum.inr (b,res b) : S ⊕ (Bool × T))) e⟩

theorem available (w : W) (a : A) : Live (step a) (.start w) :=
  ⟨.tried w a false,w,false,rfl,rfl⟩

theorem answers :
    ForceMatches step (same read outcome) ↔
      ∀ w w', read w = read w' → ∀ a, ∃ c, outcome w a = outcome w' c := by
  constructor
  · intro h w w' e a
    obtain ⟨c,_,test⟩ := h (x := .start w) (y := .start w')
      (congrArg Sum.inl e) (available w a)
    exact ⟨c,(matchTrial (read := read)).mp test⟩
  rintro h x y eq a ⟨z,w,b,rfl,rfl⟩
  cases y with
  | tried => contradiction
  | start w' =>
    obtain ⟨c,ok⟩ := h w w' (Sum.inl.inj eq) a
    exact ⟨c,available _ _,(matchTrial (read := read)).mpr ok⟩

theorem action :
    UniformFor step (same read outcome) ↔
      ∀ w a, ∃ c, ∀ w', read w = read w' → outcome w a = outcome w' c := by
  rw [uniformFor_iff (equiv _ _)]
  constructor
  · intro h w a
    obtain ⟨c,all⟩ := h (available w a)
    exact ⟨c,fun w' e => (matchTrial (read := read)).mp
      (all (y := .start w') (congrArg Sum.inl e)).2⟩
  rintro h x a ⟨z,w,b,rfl,rfl⟩
  obtain ⟨c,ok⟩ := h w a
  refine ⟨c,?_⟩
  intro y eq
  cases y with
  | tried => contradiction
  | start w' =>
    exact ⟨available _ _,(matchTrial (read := read)).mpr (ok w' (Sum.inl.inj eq))⟩

end JointDecision.Trials
