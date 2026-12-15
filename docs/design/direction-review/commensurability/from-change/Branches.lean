import Decision

/-! Generate tests from an unlabelled fork. A terminal split is a
sufficient source of conflict, not its only source. -/
set_option autoImplicit false
namespace Change

open Dao.Core.Unfolding
universe u
variable {S : Type u} (r : S → S → Prop)

def Apart (x : S) :=
  ∃ y z, Reach (drift r) x y ∧ Reach (drift r) x z ∧
    ¬ ∃ t, Reach (drift r) y t ∧ Reach (drift r) z t

def cones (y z : S) (i : Bool) := Reach (drift r) (if i then z else y)

theorem along {x y : S} {w : List PUnit.{u+1}} (path : Trace (drift r) x w y)
    (p : S → Prop) (atEnd : p y) {n : Nat} (enough : w.length ≤ n) :
    Win (steer r) p n x := by
  induction path generalizing n with
  | nil => exact now _ atEnd n
  | cons h _ ih =>
    cases n with
    | zero => simp at enough
    | succ n =>
      exact steerNext.mpr (.inr ⟨_,h,ih atEnd (Nat.le_of_succ_le_succ enough)⟩)

theorem realised {p : S → Prop} {x : S} {n : Nat} (w : Win (steer r) p n x) :
    ∃ y, Reach (drift r) x y ∧ p y := by
  induction n generalizing x with
  | zero => exact ⟨x,.refl _ _,w⟩
  | succ n ih =>
    rcases steerNext.mp w with done | ⟨y,e,h⟩
    · exact ⟨x,.refl _ _,done⟩
    obtain ⟨z,yz,ok⟩ := ih h
    exact ⟨z,(Reach.ofStep (P := drift r) (a := PUnit.unit) e).trans yz,ok⟩

theorem durable (y z : S) (i : Bool) : Invariant (steer r) (cones r y z i) := by
  rintro s a t ⟨edge,rfl⟩ path
  exact path.trans (.ofStep (a := PUnit.unit) edge)

/-- The two demands come from the branching itself, with a *common*
deadline. At no stage do we order them by desirability. -/
theorem apartIff (s : S) :
    Apart r s ↔ ∃ y z n, (∀ i, Win (steer r) (cones r y z i) n s) ∧
      ∀ m, ¬ Win (steer r) (Together (cones r y z)) m s := by
  constructor
  · rintro ⟨y,z,⟨u,p⟩,⟨v,q⟩,split⟩
    refine ⟨y,z,max u.length v.length,?_,?_⟩
    · intro i
      cases i
      · exact along r p _ (.refl _ _) (Nat.le_max_left _ _)
      · exact along r q _ (.refl _ _) (Nat.le_max_right _ _)
    · intro m h
      obtain ⟨t,_,both⟩ := realised r h
      exact split ⟨t,both false,both true⟩
  · rintro ⟨y,z,n,each,never⟩
    obtain ⟨a,sa,ya⟩ := realised r (each false)
    obtain ⟨b,sb,zb⟩ := realised r (each true)
    refine ⟨a,b,sa,sb,?_⟩
    rintro ⟨t,at',bt⟩
    obtain ⟨u,path⟩ := sa.trans at'
    apply never u.length
    apply along r path _ _ (Nat.le_refl _)
    intro i
    cases i
    · exact ya.trans at'
    · exact zb.trans bt

/-- No exogenous goal names: a non-rejoining pair forces a reachable
decision with crossing protections under control of all edges. -/
theorem generated {s : S} (split : Apart r s) :
    ∃ y z n w t k, Trace (steer r) s w t ∧ w.length + (k+1) = n ∧
      (∀ i, Win (steer r) (cones r y z i) n s) ∧
      (∀ m, ¬ Win (steer r) (Together (cones r y z)) m s) ∧
      (¬ ∃ a, Open (steer r) (cones r y z) k t a) ∧
      Cross (steer r) (cones r y z) k t := by
  obtain ⟨y,z,n,each,never⟩ := (apartIff r s).mp split
  have fin : ∃ xs : List Bool, ∀ i, i ∈ xs := ⟨[false,true], by decide⟩
  obtain ⟨w,t,k,path,time,_,stuck,cross⟩ :=
    decision (steer r) (cones r y z) (durable r y z) fin (n := n) (s := s)
      ⟨each,never n⟩
  exact ⟨y,z,n,w,t,k,path,time,each,never,stuck,cross⟩

end Change
