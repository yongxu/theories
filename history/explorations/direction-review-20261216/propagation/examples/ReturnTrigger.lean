import WordRoutes
import PastRoutes

/-! Allow a later launch triggered by the earliest
completion of any finite word from a common start. The word's
length is not bounded. Each hop returns to the observer before
the next one starts. -/
namespace Radar.Radiation.Signal
noncomputable section
open Filter Topology Set Maxwell LinearMap Optics.Extra
open scoped ContDiff

variable {X : Type*} {R : X → X → Prop} {Q P B : Set X} {x y z l h k : X}
    {L U : List (Set X)}

def EarliestAt (R : X → X → Prop) (Q : Set X) (L : List (Set X)) (x y : X) :=
  y ∈ Q ∧ Route R Q L x y ∧ ∀ z ∈ Q, Route R Q L x z → R y z

def Trigger (R : X → X → Prop) (Q P B : Set X) (x y : X) :=
  ∃ w, EarliestAt R Q (plans P B w) x y

theorem first_seen {D : X → X → Prop} (a : First R D Q L x y) : EarliestAt R Q L x y :=
  ⟨a.1,a.2.2⟩

theorem divide (P B : Set X) (w : List Bool) (n : ℕ) :
    (plans P B w).Sublist (List.replicate n P) ∨
    (List.replicate (n+1) P).Sublist (plans P B w) ∨
    [B].Sublist (plans P B w) := by
  induction w generalizing n with
  | nil => exact .inl (List.nil_sublist _)
  | cons c w ih =>
    cases c with
    | true => exact .inr (.inr (List.singleton_sublist.mpr List.mem_cons_self))
    | false =>
      cases n with
      | zero => exact .inr (.inl (List.singleton_sublist.mpr List.mem_cons_self))
      | succ n =>
        rw [List.replicate_succ,List.replicate_succ]
        rcases ih n with v|v|v
        · exact .inl (v.cons_cons P)
        · exact .inr (.inl (v.cons_cons P))
        exact .inr (.inr (v.cons P))

variable (chain : ∀ {a b c : X}, R a b → R b c → R a c)
include chain

theorem forget (s : L.Sublist U) (m : Route R Q U x y) : Route R Q L x y := by
  induction s generalizing x with
  | slnil => exact m
  | cons a _ ih =>
    obtain ⟨b,_,⟨c,_,u,v⟩,l⟩ := m
    exact source (R := R) chain (chain u v) (ih l)
  | cons_cons a _ ih =>
    obtain ⟨b,i,h,f⟩ := m
    exact ⟨b,i,h,ih f⟩

theorem before_more (a : EarliestAt R Q L x y) (b : EarliestAt R Q U x z)
    (s : L.Sublist U) : R y z :=
  a.2.2 _ b.1 (forget chain s b.2.1)

theorem independent {n : ℕ} (a : EarliestAt R Q (List.replicate n P) x l)
    (b : EarliestAt R Q (List.replicate (n+1) P) x h) (c : EarliestAt R Q [B] x k)
    (u : ¬ R y l) (v : ¬ R h y) (w : R h k) : ¬ Trigger R Q P B x y := by
  rintro ⟨L,g⟩
  rcases divide P B L n with j|j|j
  · exact u (before_more (R := R) chain g a j)
  · exact v (before_more (R := R) chain b g j)
  exact v (chain w (before_more (R := R) chain c g j))

theorem in_gap (total : ∀ {a b}, a ∈ Q → b ∈ Q → R a b ∨ R b a)
    (a : Earlier R Q [B] l [B,P] x) (b : Earlier R Q [P,B] l [P,B,P] x)
    (c : Earlier R Q [B,P] x [B] h) (d : Earlier R Q [P,B,P] x [P,B] h)
    (test : Tilted R Q P B x y ∨ Reversed R Q P B x y) : ¬R y l ∧ ¬R h y := by
  rcases test with t|t
  · exact ⟨crossing (R := R) (Q := Q) chain total t.1 a,
      crossing (R := R) (Q := Q) chain total d t.2⟩
  exact ⟨crossing (R := R) (Q := Q) chain total t.2 b,
    crossing (R := R) (Q := Q) chain total c t.1⟩

end
end Radar.Radiation.Signal
