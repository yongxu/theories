import SeedSafeTest
import SeedBacking

/-!
Two candidate extensions of a shared, reversible-in-reachability experiment.
Can *some* new intervention reveal a difference without losing the capacity
to investigate? Decidable equality on positions. No bound on their number.
-/
namespace Seed

/-- Any old position can be reached from any other. Distinct positions
are distinguished by old experiments, but the immediate reading need not
distinguish them. The last premise ensures the trial has something to ask. -/
structure Base (X B : Type) where
  step : X → B → X
  see : X → Bool
  go : ∀ x y, ∃ w : List B, w.foldl step x = y
  tell : ∀ x y, x ≠ y → ∃ w : List B, see (w.foldl step x) ≠ see (w.foldl step y)
  blind : ∃ x y, x ≠ y ∧ see x = see y

namespace Base

variable {X B C : Type}
abbrev Extra (X C : Type) := X → C → Option X
abbrev Word (B C : Type) := List (B ⊕ C)
variable (b : Base X B)

def act (p : Extra X C) : Option X → B ⊕ C → Option X
  | none, _ => none
  | some x, .inl a => some (b.step x a)
  | some x, .inr a => p x a

def atEnd (p : Extra X C) (s : X) (u : Word B C) := u.foldl (b.act p) (some s)

def output (b : Base X B) (x : Option X) := x.any b.see
def read (p : Extra X C) (s : X) (u : Word B C) := b.output (b.atEnd p s u)

variable {b} {p q : Extra X C} {s x y : X} {u v : Word B C}

theorem dead (b : Base X B) (p : Extra X C) (w : Word B C) :
    w.foldl (b.act p) none = none := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem old (b : Base X B) (p : Extra X C) (w : List B) (x : X) :
    (w.map Sum.inl).foldl (b.act p) (some x) = some (w.foldl b.step x) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => exact ih _

theorem along (h : b.atEnd p s u = some x) (w : List B) :
    b.atEnd p s (u ++ w.map Sum.inl) = some (w.foldl b.step x) := by
  unfold atEnd at *
  rw [fold,h,old]

theorem next (h : b.atEnd p s u = some x) (c : C) :
    b.atEnd p s (u ++ [.inr c]) = p x c := by
  unfold atEnd at *
  rw [fold,h]
  rfl

theorem continues (e : b.atEnd p s u = b.atEnd p s v) : Same (b.read p s) u v := by
  intro w
  unfold read atEnd at *
  rw [fold,fold,e]

theorem getTo (h : b.atEnd p s u = some x) (e : b.atEnd p s v = some y) :
    Reach (b.read p s) u v := by
  obtain ⟨w,m⟩ := b.go x y
  exact ⟨_,continues ((along h w).trans ((congrArg some m).trans e.symm))⟩

theorem opportunity (h : b.atEnd p s u = some x) :
    Opportunity (b.read p s) u := by
  obtain ⟨a,d,ne,hid⟩ := b.blind
  obtain ⟨toA,l⟩ := b.go x a
  obtain ⟨toD,r⟩ := b.go x d
  obtain ⟨test,diff⟩ := b.tell a d ne
  have a1 := (along h toA).trans (congrArg some l)
  have d1 := (along h toD).trans (congrArg some r)
  have trial : Trial (b.read p s) u (u ++ toA.map Sum.inl) (u ++ toD.map Sum.inl)
      (test.map Sum.inl) := by
    refine ⟨.via ..,.via ..,?_,?_⟩
    · unfold read
      rw [a1,d1]; exact hid
    · unfold read
      rw [along a1 test,along d1 test]; exact diff
  exact trial.first (getTo (along a1 test) h) (getTo (along d1 test) h)

theorem alive (h : Opportunity (b.read p s) u) : ∃ x, b.atEnd p s u = some x := by
  cases e : b.atEnd p s u with
  | some x => exact ⟨_,rfl⟩
  | none =>
    obtain ⟨a,d,w,t,_⟩ := h.all 1
    obtain ⟨i,j,_,_,ne⟩ := t.varies
    unfold read atEnd at *
    rw [fold,fold,e,dead,dead] at ne
    exact False.elim (ne rfl)

theorem lights (b : Base X B) (x : X) : ∃ w, b.see (List.foldl b.step x w) = true := by
  obtain ⟨a,d,ne,_⟩ := b.blind
  obtain ⟨w,h⟩ := b.tell a d ne
  have lit : ∃ y, b.see y = true := by
    cases l : b.see (w.foldl b.step a) with
    | true => exact ⟨_,l⟩
    | false =>
      cases r : b.see (w.foldl b.step d) with
      | true => exact ⟨_,r⟩
      | false => exact False.elim (h (l.trans r.symm))
  obtain ⟨y,r⟩ := lit
  obtain ⟨v,t⟩ := b.go x y
  exact ⟨v,(congrArg b.see t).trans r⟩

/-- Having no more distinguishable questions at a shared, surviving point
already implies that every intervention has the same effect everywhere. -/
theorem determined [DecidableEq X] {l r : Option X}
    (agree : ∀ w : List B, b.output ((w.map Sum.inl).foldl (b.act p) l) =
      b.output ((w.map Sum.inl).foldl (b.act q) r)) : l = r := by
  cases l with
  | none =>
    cases r with
    | none => rfl
    | some y =>
      obtain ⟨w,e⟩ := b.lights y
      have now := agree w
      rw [dead,old] at now
      exact False.elim (Bool.false_ne_true (now.trans e))
  | some x =>
    cases r with
    | none =>
      obtain ⟨w,e⟩ := b.lights x
      have now := agree w
      rw [old,dead] at now
      exact False.elim (Bool.false_ne_true (now.symm.trans e))
    | some y =>
      by_cases eq : x = y
      · exact congrArg some eq
      obtain ⟨w,ne⟩ := b.tell x y eq
      have now := agree w
      rw [old,old] at now
      exact False.elim (ne now)

theorem recover [DecidableEq X] (a : b.atEnd p s u = some x)
    (d : b.atEnd q s u = some x)
    (agree : ∀ v, b.read p s (u ++ v) = b.read q s (u ++ v)) :
    ∀ y c, p y c = q y c := by
  intro y c
  obtain ⟨w,h⟩ := b.go x y
  have l := next ((along a w).trans (congrArg some h)) c
  have r := next ((along d w).trans (congrArg some h)) c
  apply determined (b := b) (p := p) (q := q)
  intro t
  have e := agree (w.map Sum.inl ++ ([.inr c] ++ t.map Sum.inl))
  rw [← assoc,← assoc] at e
  unfold read atEnd at e
  unfold atEnd at l r
  rw [fold (b.act p),fold (b.act q),l,r] at e
  exact e

/-- Same place, same new operation, both yield a position, but different
positions. No named protocol, utility or classifier appears here. -/
def Split (p q : Extra X C) :=
  ∃ x c y z, p x c = some y ∧ q x c = some z ∧ y ≠ z

def Learnable (b : Base X B) (s : X) (p q : Extra X C) :=
  ∃ (R : Type) (out : R → Word B C → Bool) (c : Session (B ⊕ C) Bool R),
    Solves out c (b.read p s) [] ∧ Solves out c (b.read q s) []

private theorem prefixLive {a : B ⊕ C} (h : b.atEnd p s (u ++ [a]) = some x) :
    ∃ z, b.atEnd p s u = some z ∧ b.act p (some z) a = some x := by
  unfold atEnd at h
  rw [fold] at h
  cases e : b.atEnd p s u with
  | some z =>
    unfold atEnd at e
    rw [e] at h
    exact ⟨z,rfl,h⟩
  | none =>
    unfold atEnd at e
    rw [e,dead] at h
    cases h

private theorem firstApart [DecidableEq X] (u : Word B C) (a : b.atEnd p s u = some x)
    (d : b.atEnd q s u = some y) : x = y ∨ Split p q := by
  induction u using snocInduct generalizing x y with
  | start => exact .inl (Option.some.inj (a.symm.trans d))
  | step u c ih =>
    obtain ⟨l,past,lx⟩ := prefixLive a
    obtain ⟨r,prior,ry⟩ := prefixLive d
    rcases ih past prior with rfl | done
    · cases c with
      | inl old => exact .inl (Option.some.inj (lx.symm.trans ry))
      | inr op =>
        by_cases e : x = y
        · exact .inl e
        · exact .inr ⟨_,op,_,_,lx,ry,e⟩
    · exact .inr done

/-- The sufficient probe contains exactly one use of a new operation. -/
theorem probe (b : Base X B) (s : X) (diff : Split p q) :
    ∃ (w : List B) (c : C) (v : List B),
      let u : Word B C := (w.map Sum.inl ++ [.inr c]) ++ v.map Sum.inl
      b.read p s u ≠ b.read q s u ∧ Opportunity (b.read p s) u ∧ Opportunity (b.read q s) u := by
  obtain ⟨x,c,y,z,l,r,ne⟩ := diff
  obtain ⟨w,e⟩ := b.go s x
  obtain ⟨v,h⟩ := b.tell y z ne
  have arrive (o : Extra X C) : b.atEnd o s (w.map Sum.inl) = some x :=
    (b.old o w s).trans (congrArg some e)
  have one := along ((next (arrive p) c).trans l) v
  have two := along ((next (arrive q) c).trans r) v
  refine ⟨w,c,v,?_,opportunity one,opportunity two⟩
  unfold read
  rw [one,two]; exact h

/-- Either both extensions agree throughout, or some difference can
be learned by a new operation whose two possible outcomes both survive.
No decision procedure for an infinite experiment space is asserted. -/
theorem extensionIff (b : Base X B) [DecidableEq X] (s : X) (p q : Extra X C) :
    b.Learnable s p q ↔ (∀ x c, p x c = q x c) ∨ Split p q := by
  constructor
  · rintro ⟨R,out,c,l,r⟩
    obtain ⟨w,live,other,goal⟩ := firstSafe l r
    obtain ⟨x,a⟩ := alive live
    obtain ⟨y,d⟩ := alive other
    rcases firstApart w a d with rfl | good
    · rcases goal with ne | same
      · exact False.elim (ne (congrArg b.output (a.trans d.symm)))
      · exact .inl (recover a d same)
    · exact .inr good
  · rintro (same | diff)
    · have path (u : Word B C) : b.atEnd p s u = b.atEnd q s u := by
        induction u using snocInduct with
        | start => rfl
        | step u c ih =>
          unfold atEnd at *
          rw [fold (b.act p),fold (b.act q),ih]
          cases u.foldl (b.act q) (some s) with
          | none => rfl
          | some x =>
            cases c with
            | inl _ => rfl
            | inr c => exact same x c
      refine ⟨Unit,fun _ => b.read p s,.finish (),
        ⟨fun _ => rfl,opportunity (x := s) rfl⟩,
        ⟨fun u => congrArg b.output (path u),opportunity (x := s) rfl⟩⟩
    · obtain ⟨w,c,v,ne,l,r⟩ := b.probe s diff
      let u : Word B C := w.map Sum.inl ++ [.inr c] ++ v.map Sum.inl
      let predict (o : Bool) (t : Word B C) :=
        if o = b.read p s u then b.read p s (u ++ t) else b.read q s (u ++ t)
      refine ⟨Bool,predict,.probe u (fun o => .finish o),⟨?_,l⟩,⟨?_,r⟩⟩
      · intro t
        change predict (b.read p s u) t = b.read p s (u ++ t)
        exact if_pos rfl
      · intro t
        change predict (b.read q s u) t = b.read q s (u ++ t)
        exact if_neg (fun h => ne h.symm)

end Base
end Seed
