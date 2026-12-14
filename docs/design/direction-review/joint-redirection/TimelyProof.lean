import Calendar

/-!
A local source may acquire or lose its ability to distinguish the
two inputs at any time. Neither voter can react to the other input.
Knowing the time and being allowed to change one's answer do not
improve on voting precisely where the two readings differ.
-/
set_option autoImplicit false
namespace JointDecision.Calendar
open RosterRevoke OneWindow
open JointPoll (Profile)

variable {T M : Type}

abbrev View (M : Type) := Nat → Prop → M
abbrev Rule (M : Type) := Nat → Nat → M → Prop
def reveals (o : View M) (k : Nat) := o k True ≠ o k False

def answers (p q : View M) (f : Rule M) (r : Profile) : Rules :=
  fun i k => f i k (if i = 1 then p k (r 0) else q k (r 1))

def signals (w : T → List Notice) (p q : View M) (f : Rule M) : Signal (Fin 2) T :=
  fun r t => passes (w t) (answers p q f r)

def inTime (w : T → List Notice) (cost due : Nat) (u v : Nat → Prop) :=
  ∀ t, ∃ j, j + cost ≤ due ∧ has (slots (w t) j) 1 u ∧ has (slots (w t) j) 3 v

def affirmative (p q : View M) : Rule M :=
  fun i k m => if i = 1 then m ≠ p k False else m ≠ q k False

theorem timely (w : T → List Notice) (p q : View M) (cost due : Nat)
    (h : inTime w cost due (reveals p) (reveals q)) :
    prompt cost due (signals w p q (affirmative p q)) := by
  constructor
  · intro r t j _ pass
    obtain ⟨⟨k,_,v⟩,⟨l,_,u⟩⟩ := (both ..).mp pass
    simp [answers,affirmative] at v u
    have yes : r 0 := Classical.byContradiction fun no => v (by simp [no])
    have also : r 1 := Classical.byContradiction fun no => u (by simp [no])
    intro i
    have e : i = 0 ∨ i = 1 := by omega
    exact e.elim (fun eq => eq.symm ▸ yes) (fun eq => eq.symm ▸ also)
  · intro r pos t
    obtain ⟨j,le,⟨k,hk,v⟩,⟨l,hl,u⟩⟩ := h t
    refine ⟨j,le,(both ..).mpr ⟨⟨k,hk,?_⟩,⟨l,hl,?_⟩⟩⟩
    · simpa [answers,affirmative,pos 0] using v
    · simpa [answers,affirmative,pos 1] using u

/-- Delete one request, keeping the other vote and the arrival times
unchanged. If the same pair could still vote then soundness would fail. -/
theorem necessary (w : T → List Notice) (p q : View M) (f : Rule M) (cost due : Nat)
    (h : prompt cost due (signals w p q f)) :
    inTime w cost due (reveals p) (reveals q) := by
  intro t
  obtain ⟨j,le,pass⟩ := h.2 (fun _ => True) (fun _ => trivial) t
  obtain ⟨⟨k,hk,v⟩,⟨l,hl,u⟩⟩ := (both ..).mp pass
  simp [answers] at v u
  refine ⟨j,le,⟨k,hk,?_⟩,⟨l,hl,?_⟩⟩
  · intro eq
    rw [eq] at v
    have bad := h.1 (fun i => i = 1) t j (by omega) ((both ..).mpr
      ⟨⟨k,hk,by simpa [answers] using v⟩,⟨l,hl,by simpa [answers] using u⟩⟩)
    exact (by decide : (0 : Fin 2) ≠ 1) (bad 0)
  · intro eq
    rw [eq] at u
    have bad := h.1 (fun i => i = 0) t j (by omega) ((both ..).mpr
      ⟨⟨k,hk,by simpa [answers] using v⟩,⟨l,hl,by simpa [answers] using u⟩⟩)
    exact (by decide : (1 : Fin 2) ≠ 0) (bad 1)

theorem criterion (w : T → List Notice) (p q : View M) (cost due : Nat) :
    (∃ f, prompt cost due (signals w p q f)) ↔ inTime w cost due (reveals p) (reveals q) :=
  ⟨fun ⟨f,h⟩ => necessary w p q f cost due h, fun h => ⟨_,timely w p q cost due h⟩⟩

theorem earlier {w : T → List Notice} {cost due : Nat} {u v x y : Nat → Prop}
    (h : inTime w cost due u v) (sx : ∀ i, u i → x i) (sy : ∀ i, v i → y i) :
    inTime w cost due x y := by
  intro t
  obtain ⟨j,le,⟨k,hk,v⟩,⟨l,hl,u⟩⟩ := h t
  exact ⟨j,le,⟨k,hk,sx _ v⟩,⟨l,hl,sy _ u⟩⟩

end JointDecision.Calendar
