import AllReaders

/-!
# Which sites must be visible on a lone cue line?

The bound ranges over arbitrary sets of integer sites and arbitrary
processing. One source must have a negative causal effect. Sufficiency
uses the original two-vote threshold with one input reversed.
-/

namespace FewSites

open Dao.Core.LocalRegeneration WorkReserve EncounterTrace AllReaders

def Uses (r : Reader) (s : Int → Bool) :=
  ∀ x y : State, (∀ i, s i = true → x i = y i) → r.output x = r.output y
def Enough (s : Int → Bool) := ∃ r, Universal r ∧ Uses r s
def Increasing (r : Reader) := ∀ x y, Below x y → r.output x = true → r.output y = true

def probe (i : Int) (reverse : Bool) : Reader where
  output x := fire (x i ^^ reverse) (x 1) (!(x 2)) false
  same e := by rw [e _,e _,e _]

theorem three : Universal (probe (-1) false) := by
  apply (AllReaders.exact _).mpr
  refine ⟨false,fun p => ?_⟩
  cases p <;> exact ⟨rfl,rfl,rfl⟩

private theorem under (p : Bool) : Below (twice p) (once p) := by
  intro i
  cases p <;> cases i with
  | negSucc n => match n with | 0 | 1 | 2 | _+3 => exact fun h => h
  | ofNat n =>
    match n with
    | 0 | 1 | 2 | _+3 =>
      first | exact fun h => h | exact fun h => False.elim (Bool.noConfusion h)

theorem negative {r : Reader} (u : Universal r) : ¬ Increasing r := by
  obtain ⟨k,t⟩ := (AllReaders.exact r).mp u
  intro hi
  have e := hi _ _ (under k)
  rw [(t k).2.1,(t k).2.2] at e
  cases k <;> exact Bool.noConfusion (e rfl)

theorem exact (s : Int → Bool) :
    Enough s ↔ s 1 = true ∧ s 2 = true ∧
      (s (-3) = true ∨ s (-2) = true ∨ s (-1) = true ∨ s 0 = true) := by
  constructor
  · rintro ⟨r,u,sensors⟩
    obtain ⟨k,t⟩ := (AllReaders.exact r).mp u
    have need (p : Bool) : s (if p then 1 else 2) = true := by
      cases e : s (if p then 1 else 2)
      · have eq : r.output (once p) = r.output (twice p) := by
          apply sensors
          intro i yes
          have no : i ≠ (if p then 1 else 2) :=
            fun h => Bool.noConfusion (e.symm.trans (h ▸ yes))
          cases p <;> cases i with
          | negSucc n => rfl
          | ofNat n =>
            match n with
            | 0 | 1 | 2 | _+3 => first | rfl | exact False.elim (no rfl)
        rw [(t p).2.1,(t p).2.2] at eq
        cases p <;> cases k <;> exact False.elim (Bool.noConfusion eq)
      · rfl
    refine ⟨need true,need false,?_⟩
    cases a : s (-3)
    · cases b : s (-2)
      · cases c : s (-1)
        · cases d : s 0
          · have eq : r.output (twice false) = r.output (twice true) := by
              apply sensors
              intro i yes
              cases i with
              | negSucc n =>
                match n with
                | 0 => exact False.elim (Bool.noConfusion (c.symm.trans yes))
                | 1 => exact False.elim (Bool.noConfusion (b.symm.trans yes))
                | 2 => exact False.elim (Bool.noConfusion (a.symm.trans yes))
                | _+3 => rfl
              | ofNat n =>
                cases n
                · exact False.elim (Bool.noConfusion (d.symm.trans yes))
                · rfl
            rw [(t false).2.2,(t true).2.2] at eq
            cases k <;> exact False.elim (Bool.noConfusion eq)
          · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  · rintro ⟨a,b,c⟩
    have make (i : Int) (v : Bool) (hi : s i = true) (e : Table (probe i v) false) :
        Enough s := by
      refine ⟨_,(AllReaders.exact _).mpr ⟨false,e⟩,fun x y h => ?_⟩
      change fire (x i ^^ v) (x 1) (!(x 2)) false = _
      rw [h _ hi,h _ a,h _ b]
      rfl
    rcases c with e|e|e|e
    · apply make _ true e
      intro p
      cases p <;> exact ⟨rfl,rfl,rfl⟩
    · apply make _ false e
      intro p
      cases p <;> exact ⟨rfl,rfl,rfl⟩
    · apply make _ false e
      intro p
      cases p <;> exact ⟨rfl,rfl,rfl⟩
    · apply make _ true e
      intro p
      cases p <;> exact ⟨rfl,rfl,rfl⟩

#print axioms three
#print axioms negative
#print axioms exact

end FewSites
