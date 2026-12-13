import MoveBack

/-!
# Which raw sites tell a fixed switch when to turn?

The two healthy phases must be left intact. From the remnant after a
double draw at −7, −4, the entire original phase is due after three
unforced updates. The only intervention offered is the fixed swap.
-/
namespace ReturnFuel.Rebuild

open Dao.Core.LocalRegeneration
open FixedContact (small)

def move (b : Bool) (s : State) := step (if b then swing s else s)
def tick (g : State → Bool) (s : State) := move (g s) s

def Timely (g : State → Bool) : Prop :=
  (∀ b, Same (tick g (small b true)) (small (!b) true)) ∧
  Same (tick g (tick g (tick g (small true false)))) (small false true)

def Marks (g : State → Bool) : Prop :=
  g (small false true) = false ∧ g (small true true) = false ∧
  g (small true false) = true ∧ g middle = false ∧ g poised = true

private theorem clocked (a b c : Bool)
    (h : Same (move c (move b (move a (small true false)))) (small false true)) :
    a = true ∧ b = false ∧ c = true := by
  cases a
  · cases b <;> cases c <;> exact False.elim (Bool.noConfusion (h (-4)))
  · cases b <;> cases c <;>
      first | exact ⟨rfl,rfl,rfl⟩ | exact False.elim (Bool.noConfusion (h (-11)))

theorem marksIff (g : State → Bool) : Timely g ↔ Marks g := by
  constructor
  · rintro ⟨pres,restore⟩
    have safe (p : Bool) : g (small p true) = false := by
      cases a : g (small p true)
      · rfl
      have h := pres p
      unfold tick at h
      rw [a] at h
      cases p
      · exact False.elim (Bool.noConfusion (h (-12)))
      · exact False.elim (Bool.noConfusion (h (-11)))
    obtain ⟨a,b,c⟩ := clocked (g (small true false)) (g (tick g (small true false)))
      (g (tick g (tick g (small true false)))) restore
    have e : tick g (small true false) = middle := by
      unfold tick
      rw [a]
      exact funext forth
    rw [e] at b c
    have f : tick g middle = poised := by
      unfold tick
      rw [b]
      exact funext pause
    rw [f] at c
    exact ⟨safe false,safe true,a,b,c⟩
  · rintro ⟨a,b,c,d,e⟩
    constructor
    · intro p
      unfold tick
      cases p
      · rw [a]; exact LeastSupply.enough.idle false
      · rw [b]; exact LeastSupply.enough.idle true
    · have m : tick g (small true false) = middle := by
        unfold tick
        rw [c]
        exact funext forth
      have p : tick g middle = poised := by
        unfold tick
        rw [d]
        exact funext pause
      rw [m,p,tick,e]
      exact back

/-- Exactly the two readouts already present on the left contact. -/
def sense (s : State) := !s (-7) && !s (-6)

theorem timely : Timely sense := (marksIff _).mpr ⟨rfl,rfl,rfl,rfl,rfl⟩

def Reads (I : Int → Prop) (g : State → Bool) :=
  ∀ s t : State, (∀ i, I i → s i = t i) → g s = g t

def Enough (I : Int → Prop) := ∃ g, Reads I g ∧ Timely g

/-- Three pairs of histories whose next actions must differ. Their
sets of distinguishing sites suffice for all the other pairs too. -/
def Covers (I : Int → Prop) :=
  (I (-6) ∨ I (-5)) ∧ (I (-10) ∨ I (-8) ∨ I (-6)) ∧
  (I (-9) ∨ I (-7) ∨ I (-3) ∨ I (-2) ∨ I (-1) ∨ I 0)

private theorem needed {I : Int → Prop} (h : Enough I) : Covers I := by
  classical
  obtain ⟨g,obs,p⟩ := h
  obtain ⟨_,b,c,d,e⟩ := (marksIff g).mp p
  have first : g (small true false) ≠ g (small true true) := by rw [c,b]; decide
  have next : g poised ≠ g (small true true) := by rw [e,b]; decide
  have last : g (small true false) ≠ g middle := by rw [c,d]; decide
  refine ⟨?_,?_,?_⟩
  · apply Classical.byContradiction
    intro no
    apply first
    apply obs
    intro i hi
    cases i with
    | ofNat n => cases n <;> rfl
    | negSucc n =>
      match n with
      | 4 => exact False.elim (no (.inr hi))
      | 5 => exact False.elim (no (.inl hi))
      | 0 | 1 | 2 | 3 | 6 | 7 | 8 | 9 | _+10 => rfl
  · apply Classical.byContradiction
    intro no
    apply next
    apply obs
    intro i hi
    cases i with
    | ofNat n => cases n <;> rfl
    | negSucc n =>
      match n with
      | 9 => exact False.elim (no (.inl hi))
      | 7 => exact False.elim (no (.inr (.inl hi)))
      | 5 => exact False.elim (no (.inr (.inr hi)))
      | 0 | 1 | 2 | 3 | 4 | 6 | 8 | _+10 => rfl
  · apply Classical.byContradiction
    intro no
    apply last
    apply obs
    intro i hi
    cases i with
    | ofNat n =>
      cases n
      · exact False.elim (no (.inr (.inr (.inr (.inr (.inr hi))))))
      · rfl
    | negSucc n =>
      match n with
      | 8 => exact False.elim (no (.inl hi))
      | 6 => exact False.elim (no (.inr (.inl hi)))
      | 2 => exact False.elim (no (.inr (.inr (.inl hi))))
      | 1 => exact False.elim (no (.inr (.inr (.inr (.inl hi)))))
      | 0 => exact False.elim (no (.inr (.inr (.inr (.inr (.inl hi))))))
      | 3 | 4 | 5 | 7 | 9 | _+10 => rfl


private theorem decoder {I : Int → Prop} (h : Covers I) : Enough I := by
  obtain ⟨a,b,c⟩ := h
  have first : ∃ i, I i ∧ (small true false i != small true true i) = true := by
    rcases a with u|u
    · exact ⟨-6,u,rfl⟩
    · exact ⟨-5,u,rfl⟩
  have second : ∃ i, I i ∧ (poised i != small true true i) = true := by
    rcases b with u|u|u
    · exact ⟨-10,u,rfl⟩
    · exact ⟨-8,u,rfl⟩
    · exact ⟨-6,u,rfl⟩
  have third : ∃ i, I i ∧ (small false true i == small true false i) = false ∧
      (middle i == small true false i) = false ∧ (poised i == small true false i) = true := by
    rcases c with u|u|u|u|u|u
    · exact ⟨-9,u,rfl,rfl,rfl⟩
    · exact ⟨-7,u,rfl,rfl,rfl⟩
    · exact ⟨-3,u,rfl,rfl,rfl⟩
    · exact ⟨-2,u,rfl,rfl,rfl⟩
    · exact ⟨-1,u,rfl,rfl,rfl⟩
    · exact ⟨0,u,rfl,rfl,rfl⟩
  obtain ⟨i,hi,p⟩ := first
  obtain ⟨j,hj,q⟩ := second
  obtain ⟨k,hk,f,m,y⟩ := third
  let g := fun s : State => (s k == small true false k) &&
    ((s i != small true true i) || (s j != small true true j))
  refine ⟨g,?_,(marksIff g).mpr ?_⟩
  · intro s t same
    unfold g
    rw [same i hi,same j hj,same k hk]
  · unfold Marks g
    simp [p,q,f,m,y]

theorem enoughIff (I : Int → Prop) : Enough I ↔ Covers I := ⟨needed,decoder⟩

def extra (i : Int) := i = -9 ∨ i = -7 ∨ i = -3 ∨ i = -2 ∨ i = -1 ∨ i = 0

theorem twoSites (u v : Int) :
    Enough (fun i => i = u ∨ i = v) ↔ (u = -6 ∧ extra v) ∨ (v = -6 ∧ extra u) := by
  rw [enoughIff]
  unfold Covers extra
  constructor <;> intro h <;> omega

theorem oneSite (u : Int) : ¬ Enough (fun i => i = u) := by
  rw [enoughIff]
  unfold Covers
  omega

/-- Both raw sites are sufficient, their fixed disjunction also suffices.
No separate processor memory or clock is required by this controller. -/
theorem localRead : Reads (fun i => i = -7 ∨ i = -6) sense ∧
    ∀ s t, (s (-7) || s (-6)) = (t (-7) || t (-6)) → sense s = sense t := by
  constructor
  · intro s t h
    unfold sense
    rw [h _ (.inl rfl),h _ (.inr rfl)]
  · intro s t
    unfold sense
    cases s (-7) <;> cases s (-6) <;> cases t (-7) <;> cases t (-6) <;> decide

#print axioms marksIff
#print axioms timely
#print axioms enoughIff
#print axioms twoSites
#print axioms oneSite
#print axioms localRead

end ReturnFuel.Rebuild
