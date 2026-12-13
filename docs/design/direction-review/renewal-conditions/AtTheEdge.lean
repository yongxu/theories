import TouchLimit

/-!
# Using the old answer without losing it two ticks later

A reader starts at 10, takes a step to 9 without contact, and
returns after a possible draw at sites 9 and 10. First give the two
sites separate takers. A joint strike is the special case of both.
The left side may grow. The relevant boundary is on the right.
-/
namespace ReturnFuel.Rebuild.Fault.Front.Touch

open Dao.Core.LocalRegeneration
open TripleGrowth (Solid stepSolid)

def Upper (s : State) (k : Int) := ∀ i, k < i → s i = false

def Stores (here : Bool) (s : State) :=
  Solid s (-10) (tip here) ∧ (here = true → Upper s 9)

def Offers (here : Bool) (s : State) :=
  Solid s (-10) (tip here+1) ∧ (here = true → Upper s 10)

def drawAt (s : State) (nine ten : Bool) : State := fun i =>
  if i = 9 then s i && !nine else if i = 10 then s i && !ten else s i

def retire (s : State) (nine ten : Bool) := step (switchAt (drawAt s nine ten))

def idle (s : State) := step (switchAt s)

theorem stationary {s : State} (left : s (-10) = true) (right : s (-8) = true) :
    switchAt s = s := by
  unfold switchAt
  split
  · funext i
    unfold swing flipAt
    split
    · subst i; exact right.trans left.symm
    split
    · subst i; exact left.trans right.symm
    rfl
  rfl

theorem already (here : Bool) : Stores here (openAt here 0).field := by
  refine ⟨fun i l r => ?_,?_⟩
  · rw [openAt,front]
    omega
  rintro rfl i h
  apply Bool.eq_false_iff.mpr
  rw [Ne,openAt,front]
  simp [tip]; omega

theorem rising {s : State} {k : Int} (h : Upper s k) : Upper (step s) (k+1) := by
  intro i l
  rw [step,h (i-1) (by omega),h (i+1) (by omega),h (i+2) (by omega)]
  cases s (i-2) <;> rfl

variable {here : Bool} {s : State}

theorem Stores.answer (h : Stores here s) : register s 10 = here := by
  cases here
  · rw [register,h.1 10 (by decide) (by decide)]
    rfl
  · rw [register,h.2 rfl 10 (by decide),h.2 rfl (10+1) (by decide)]
    rfl

theorem Stores.offers (h : Stores here s) : Offers here (idle s) := by
  have far : 9 ≤ tip here := by cases here <;> decide
  have same := stationary (h.1 (-10) (by decide) (by omega)) (h.1 (-8) (by decide) (by omega))
  rw [idle,same]
  exact ⟨fun i l r => stepSolid _ _ _ (by omega) h.1 i (by omega) r,fun p => rising (h.2 p)⟩

theorem Offers.both (h : Offers here s) : s 9 = true ∧ s 10 = true := by
  have u : 9 ≤ tip here := by cases here <;> decide
  exact ⟨h.1 9 (by decide) (by omega),h.1 10 (by decide) (by omega)⟩

theorem normalVote (h : Offers here s) (a b : Bool) :
    retire s a b = step (drawAt s a b) ∧ Solid (drawAt s a b) (-10) 8 := by
  have u : 9 ≤ tip here := by cases here <;> decide
  have lit : Solid (drawAt s a b) (-10) 8 := by
    intro i l r
    rw [drawAt,if_neg (by omega),if_neg (by omega)]
    exact h.1 i l (by omega)
  rw [retire,stationary (lit (-10) (by decide) (by decide)) (lit (-8) (by decide) (by decide))]
  exact ⟨rfl,lit⟩

theorem renew (h : Offers here s) (ten : Bool) : Stores here (retire s true ten) := by
  obtain ⟨eq,lit⟩ := normalVote h true ten
  rw [eq]
  let t := drawAt s true ten
  have off : t 9 = false := by simp [t,drawAt]
  constructor
  · intro i l r
    by_cases close : i ≤ 9
    · exact stepSolid _ _ _ (by decide) lit i (by omega) close
    have v : here = false := by cases here; rfl; change i ≤ 9 at r; omega
    subst here
    change i ≤ 10 at r
    have next : t 11 = true := h.1 11 (by decide) (by decide)
    rw [show i = 10 by omega]
    change fire (t 8) (t 9) (t 11) (t 12) = true
    rw [show t 8 = true from lit 8 (by decide) (by decide),off,next]
    cases t 12 <;> rfl
  · intro yes i l
    have cap : Upper t 10 := by
      intro j hj
      rw [show t = drawAt s true ten from rfl,drawAt,if_neg (by omega),if_neg (by omega)]
      exact h.2 yes j hj
    rcases (show i = 10 ∨ i = 11 ∨ 11 < i by omega) with rfl|rfl|far
    · change fire (t 8) (t 9) (t 11) (t 12) = false
      rw [off,cap 11 (by decide),cap 12 (by decide)]
      cases t 8 <;> rfl
    · change fire (t 9) (t 10) (t 12) (t 13) = false
      rw [off,cap 12 (by decide),cap 13 (by decide)]
      cases t 10 <;> rfl
    · exact rising cap i far

theorem skip (h : Offers here s) (ten : Bool) :
    register (retire s false ten) 10 = false := by
  obtain ⟨eq,lit⟩ := normalVote h false ten
  have more : Solid (drawAt s false ten) (-10) 9 := by
    intro j l r
    by_cases endAt : j = 9
    · rw [endAt,drawAt,if_pos rfl,h.both.1]; rfl
    exact lit j l (by omega)
  rw [eq,register,stepSolid _ _ _ (by decide) more 10 (by decide) (by decide)]
  rfl

theorem answerAfter (h : Offers here s) (nine ten : Bool) :
    register (retire s nine ten) 10 = (here && nine) := by
  cases nine
  · rw [skip h,Bool.and_false]
  · rw [Bool.and_true]
    exact (renew h ten).answer

#print axioms already
#print axioms Stores.answer
#print axioms Stores.offers
#print axioms Offers.both
#print axioms renew
#print axioms answerAfter

end ReturnFuel.Rebuild.Fault.Front.Touch
