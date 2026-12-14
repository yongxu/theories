import LocalMenus

/-!
# Two goal languages specified before any path is chosen

Only the step relation and a clock are needed to define the families.
A threshold asks whether a given time is reached. A terminal class
asks for a stop at any time with the specified mark. No observed
choice or future policy is used in either definition.
-/
set_option autoImplicit false
namespace Beforehand

open Intrinsic Intrinsic.System Possibility RouteOpportunity EvidenceClosure DisclosedEnds

universe u v
variable {S : Type u} {B : Type v}

def Live (D : System S) (x : S) := ∃ y, D.step x y

def Tick (D : System S) (time : S → Nat) :=
  ∀ ⦃x y⦄, D.step x y → time y = time x + 1

def Reached (time : S → Nat) (n : Nat) (x : S) := n ≤ time x
def Thresholds (time : S → Nat) (p : S → Prop) := ∃ n, p = Reached time n

def Stop (D : System S) (time : S → Nat) (mark : Nat → B) (b : B) (x : S) :=
  ¬ Live D x ∧ mark (time x) = b

def Stops (D : System S) (time : S → Nat) (mark : Nat → B) (p : S → Prop) :=
  ∃ b, p = Stop D time mark b

/-- Every nonterminal descendant can still end in each of at least
two classes. These exits need not be one step away. -/
structure Supply (D : System S) (a : S) (time : S → Nat) (mark : Nat → B) : Prop where
  tick : Tick D time
  other : ∀ b : B, ∃ c, c ≠ b
  exit : ∀ ⦃x⦄, D.Reach a x → Live D x → ∀ b, May D x (Stop D time mark b)

variable {D : System S} {a x y : S} {time : S → Nat} {mark : Nat → B}

theorem still (dead : ¬ Live D x) (r : D.Reach x y) : y = x := by
  induction r with
  | refl => rfl
  | tail _ e ih => exact (dead ⟨_,ih ▸ e⟩).elim

theorem atStop (dead : ¬ Live D x) {p : S → Prop} : May D x p ↔ p x := by
  constructor
  · rintro ⟨y,r,h⟩
    exact still dead r ▸ h
  · exact fun h => ⟨x,.refl _,h⟩

theorem thresholdsStable (tick : Tick D time) : ∀ p, Thresholds time p → Persistent D p := by
  rintro p ⟨n,rfl⟩ x y r h
  induction r with
  | refl => exact h
  | tail _ e ih =>
    exact Nat.le_trans ih (Nat.le_of_succ_le (Nat.le_of_eq (tick e).symm))

theorem stopsStable (D : System S) (time : S → Nat) (mark : Nat → B) :
    ∀ p, Stops D time mark p → Persistent D p := by
  rintro p ⟨b,rfl⟩ x y r h
  exact (still h.1 r).symm ▸ h

variable (env : Supply D a time mark)
include env

/-- A terminal outcome of a different mark cannot be reached in one
step. The existing coverage lemma supplies a live first successor. -/
theorem further (r : D.Reach a x) (live : Live D x) : ∃ y, D.step x y ∧ Live D y := by
  obtain ⟨b,diff⟩ := env.other (mark (time x + 1))
  obtain ⟨t,rt,dead,col⟩ := env.exit r live b
  obtain ⟨y,e⟩ := live
  obtain ⟨z,h,u,zu,tu⟩ := Incompatible.dense.mp (full e) t rt
  have xz : D.step x z := h.elim (fun eq => eq.symm ▸ e) id
  refine ⟨z,xz,Classical.byContradiction fun nz => diff ?_⟩
  have tz : t = z := (still dead tu).symm.trans (still nz zu)
  exact col.symm.trans (congrArg mark ((congrArg time tz).trans (env.tick xz)))

theorem beyond (r : D.Reach a x) (live : Live D x) (n : Nat) :
    ∃ v, D.Reach x v ∧ Live D v ∧ n ≤ time v := by
  induction n with
  | zero => exact ⟨x,.refl _,live,Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨u,ru,lu,h⟩ := ih
    obtain ⟨v,e,lv⟩ := further env (r.trans ru) lu
    exact ⟨v,ru.tail e,lv,Nat.le_trans (Nat.succ_le_succ h) (Nat.le_of_eq (env.tick e).symm)⟩

theorem unbounded (r : D.Reach a x) (live : Live D x) (n : Nat) :
    May D x (Reached time n) :=
  let ⟨v,rv,_,h⟩ := beyond env r live n
  ⟨v,rv,h⟩

theorem thresholdOrder (rx : D.Reach a x) (ry : D.Reach a y) :
    Preserves (future D) (Thresholds time) x y ↔
      Live D x ∨ (¬ Live D y ∧ time y ≤ time x) := by
  constructor
  · intro h
    by_cases l : Live D x
    · exact .inl l
    · refine .inr ⟨fun ly => Nat.not_succ_le_self (time x) ?_,?_⟩
      · exact (atStop l).mp (h _ ⟨_,rfl⟩ (unbounded env ry ly (time x + 1)))
      · exact (atStop l (p := Reached time (time y))).mp
          (h _ ⟨_,rfl⟩ ⟨y,.refl _,Nat.le_refl _⟩)
  · rintro (l|⟨d,h⟩) _ ⟨n,rfl⟩ hit
    · exact unbounded env rx l n
    · exact ⟨x,.refl _,Nat.le_trans ((atStop d).mp hit) h⟩

theorem stopOrder (rx : D.Reach a x) (ry : D.Reach a y) :
    Preserves (future D) (Stops D time mark) x y ↔
      Live D x ∨ (¬ Live D y ∧ mark (time y) = mark (time x)) := by
  constructor
  · intro h
    by_cases l : Live D x
    · exact .inl l
    · obtain ⟨b,other⟩ := env.other (mark (time x))
      have dead : ¬ Live D y :=
        fun ly => other ((atStop l).mp (h _ ⟨b,rfl⟩ (env.exit ry ly b))).2.symm
      exact .inr ⟨dead,((atStop l).mp
        (h _ ⟨mark (time y),rfl⟩ ⟨y,.refl _,dead,rfl⟩)).2.symm⟩
  · rintro (l|⟨d,h⟩) _ ⟨b,rfl⟩ hit
    · exact env.exit rx l b
    · by_cases l : Live D x
      · exact env.exit rx l b
      · exact ⟨x,.refl _,l,h.symm.trans ((atStop d).mp hit).2⟩

#print axioms still
#print axioms atStop
#print axioms thresholdsStable
#print axioms stopsStable
#print axioms further
#print axioms beyond
#print axioms unbounded
#print axioms thresholdOrder
#print axioms stopOrder

end Beforehand
