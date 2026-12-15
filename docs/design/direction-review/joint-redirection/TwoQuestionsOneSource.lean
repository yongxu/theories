import WhenTheRecordMatters

/-! Same four places, same pair at the start and same stock when
the question is announced. The two inquiries involve disjoint groups
of partners, although each group helped generate the other. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Four
open Composite Finset
set_option maxRecDepth 4096

abbrev M := Equiv.Perm (Fin 4)
def tr (i j : Fin 4) : M := Equiv.swap i j

def a := tr 2 3
def b := tr 1 3
def c := tr 0 1
def d := tr 0 3 * tr 0 2 * tr 0 1
def e := tr 0 2
def f := tr 0 3 * tr 0 1 * tr 0 2
def g := tr 0 1 * tr 0 2 * tr 0 3
def h := tr 0 2 * tr 0 1 * tr 0 3
def u := tr 0 1 * tr 2 3
def v := tr 0 2 * tr 1 3
def w := tr 0 3 * tr 1 2
def q := tr 0 2 * tr 0 3

def source : State M := {b,h}
def stock : State M := {a,b,c,d,e,f,g,h}
def making : Script M :=
  [(h,b),(h,q),(q,d),(c,q),(q,g),(g,b),(w,h),(w,d),(g,b),(f,d)]

theorem encountered : Live source making ∧ run source making = stock ∧ stock.card = 8 := by
  simp only [making,Live]
  decide

/-- The extra call may be deliberately left unknown. Revealing only
the scheduled number of trials cannot distinguish these deliveries. -/
theorem deliveries :
    step stock a a = stock ∧ step stock b g = insert u stock ∧
    step stock a h = insert v stock ∧ u ∉ stock ∧ v ∉ stock := by decide

theorem contacts :
    actsWith stock u = {b,d,e,g} ∧ actsWith stock v = {a,c,f,h} ∧
    Disjoint (actsWith stock u) (actsWith stock v) := by decide

def left : Scene stock :=
  ⟨u,2,by decide,enoughForOne (by decide) (by decide) le_rfl⟩
def right : Scene stock :=
  ⟨v,2,by decide,enoughForOne (by decide) (by decide) le_rfl⟩

theorem each : costly left ∧ costly right :=
  ⟨(atAny left.absent (by decide) le_rfl).mpr ⟨by decide,atTwo⟩,
    (atAny right.absent (by decide) le_rfl).mpr ⟨by decide,atTwo⟩⟩

def both (s : Scene stock) := s = left ∨ s = right

theorem identified :
    ¬fixedByStructure (individual (one left)) ∧ ¬fixedByStructure (individual (one right)) ∧ fixedByStructure (individual both) := by
  refine ⟨oneNotEnough each.1,oneNotEnough each.2,(byNames _).mpr ?_⟩
  intro x
  by_cases act : x.val*u = u*x.val
  · exact ⟨left,.inl rfl,each.1,act⟩
  refine ⟨right,.inr rfl,each.2,?_⟩
  by_contra bad
  exact disjoint_left.mp contacts.2.2
    (mem_filter.mpr ⟨x.property,act⟩) (mem_filter.mpr ⟨x.property,bad⟩)

end JointDecision.Attempts.Futures.Handoff.Four
