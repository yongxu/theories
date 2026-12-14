import FormAgain

/-! A shared old component can distinguish recycling from an
independent fresh mode. All four rows arise by the old division law. -/
namespace Division.Return.Shared
open Division.Demo

abbrev Sites := Option Demo.I
abbrev Modes := Option Demo.K
def left : Sites := some Demo.a
def middle : Sites := some Demo.m
def right : Sites := some Demo.b
def fourth : Sites := none

def row (x y : ℤ) : Row Modes
  | none => 0
  | some none => x
  | some (some _) => y

def start : Stock Sites Modes
  | none => row 0 (-1)
  | some none => row 1 1
  | some (some none) => row (-1) 1
  | some (some (some _)) => row 0 (-1)

theorem generation : Event (three 1 1 1) Demo.b start := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro (_|(_|⟨⟩)) ne
    · funext k; rcases k with _|(_|(_|e))
      · rfl
      · rfl
      · rfl
      · nomatch e
    · funext k; rcases k with _|(_|(_|e))
      · rfl
      · rfl
      · rfl
      · nomatch e
    · exact False.elim (ne rfl)
  · rintro (_|(_|(_|e))) <;> rfl
  · rintro (_|(_|e)) <;> first | decide | exact nomatch e

theorem reachable : Formed start := .next (shares 1).1 generation

theorem coeff (x y a b : ℤ) :
    gain (row x y) (row a b) = -(x*a+y*b) := by
  simp [gain,row,Fintype.sum_option]

theorem before : ¬Meets start left middle := by
  have z : gain (start left) (start middle) = 0 := by
    change gain (row 1 1) (row (-1) 1) = _
    rw [coeff]; decide
  exact fun h => h.2 z

theorem use : Ready start middle right := by
  have g : gain (start middle) (start right) = 1 := by
    change gain (row (-1) 1) (row 0 (-1)) = 1
    rw [coeff]; decide
  have n : size (start right) = 1 := by
    change -gain (row 0 (-1)) (row 0 (-1)) = 1
    rw [coeff]; decide
  exact ⟨by decide,g,fit n g⟩

def result := step start middle right

theorem real : React start middle right result := by
  apply react_iff.mpr
  refine ⟨use,Or.inr ?_,rfl⟩
  change -gain (row 0 (-1)) (row 0 (-1)) = 1
  rw [coeff]; decide

theorem returned : result middle = row 0 1 := by
  rw [result,source]
  funext k
  rw [(compute _ _ k).1]
  rcases k with _|(_|(_|e)) <;> rfl

theorem delivered : result right = row (-1) (-1) := by
  rw [result,target _ use.1]
  funext k
  rw [(compute _ _ k).2,(compute _ _ k).1]
  rcases k with _|(_|(_|e)) <;> rfl

theorem stayed : result left = row 1 1 ∧ result fourth = row 0 (-1) := by
  constructor
  · exact outside start (by decide : left ≠ middle) (by decide : left ≠ right)
  · exact outside start (by decide : fourth ≠ middle) (by decide : fourth ≠ right)

theorem newly_visible :
    gain (result left) (result middle) = -1 ∧
    gain (result left) (result right) = 2 ∧
    gain (splitView start middle right (some left)) (splitView start middle right none) = 0 := by
  rw [stayed.1,returned,delivered,coeff,coeff]
  refine ⟨by decide,by decide,?_⟩
  have e : Split (pay start middle right) right (splitView start middle right) :=
    division _ _ _ _
  rw [e.away left (by decide),gain,Fintype.sum_option]
  simp [splitView,divide,extend]

theorem complete (i j : Sites) (ne : i ≠ j) : Meets result i j := by
  have cases4 (i : Sites) : i = left ∨ i = middle ∨ i = right ∨ i = fourth := by
    rcases i with _|(_|(_|⟨⟩)) <;> simp [left,middle,right,fourth,a,m,b]
  refine ⟨ne,?_⟩
  rcases cases4 i with rfl|rfl|rfl|rfl <;>
    rcases cases4 j with rfl|rfl|rfl|rfl <;>
    first | exact False.elim (ne rfl) |
      (simp only [stayed.1,stayed.2,returned,delivered,coeff]; decide)

theorem not_relabelling :
    ¬∃ f : Sites ≃ Sites, ∀ i j, Meets start i j ↔ Meets result (f i) (f j) := by
  rintro ⟨f,h⟩
  exact before ((h _ _).mpr (complete _ _ (f.injective.ne (by decide : left ≠ middle))))

/-- The new edge is not a unit-return event. It can transfer data
under the original signed rule. -/
theorem distinguishes (v : Values Sites) (x : ℤ) :
    Allowed result [(left,middle)] ∧
    exchange result (adjust v left x) [(left,middle)] middle =
      exchange result v [(left,middle)] middle - x := by
  refine ⟨⟨complete _ _ (by decide),trivial⟩,?_⟩
  simp [exchange,pass,effect,adjust,spike,newly_visible.1,show middle ≠ left by decide]
  ring

end Division.Return.Shared
